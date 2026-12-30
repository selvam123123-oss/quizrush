#!/usr/bin/env python3
"""
QuizRush Live Cloud
Python 3.10+
No external dependencies.

Local:
    python quizrush_cloud.py

Render:
    Build command: python --version
    Start command: python quizrush_cloud.py

Environment:
    PORT: HTTP listening port, default 8080.

Quizzes persist in browser localStorage.
JSON export/import provides portable backups.
Live rooms are temporary and disappear on server restart.

Designed for public hobby use, not production-grade hosting.
"""

import os
import re
import sys
import json
import time
import math
import hmac
import signal
import secrets
import hashlib
import threading
import unicodedata

from collections import OrderedDict
from http.server import BaseHTTPRequestHandler, HTTPServer
from socketserver import ThreadingMixIn
from urllib.parse import urlsplit


# ============================================================
# CONFIGURATION
# ============================================================

PORT = int(os.environ.get("PORT", "8080"))

MAX_ROOMS = 24
MAX_PLAYERS = 100
MAX_QUESTIONS = 60
MAX_BODY = 256 * 1024
MAX_THREADS = 48
MAX_RATE_KEYS = 20000

ROOM_IDLE_TTL = 45 * 60
ROOM_MAX_AGE = 6 * 60 * 60
FINISHED_TTL = 15 * 60

SOCKET_TIMEOUT = 8
POLL_INTERVAL = 1.0

TIME_LIMITS = (5, 10, 15, 20, 30, 45, 60, 90, 120)

THEMES = (
    "purple", "blue", "green",
    "orange", "pink", "dark"
)

PUBLIC_HOST = os.environ.get(
    "RENDER_EXTERNAL_HOSTNAME", ""
).strip().lower()

LOCK = threading.RLock()
ROOMS = {}
HOST_INDEX = {}
RATE_LIMITS = OrderedDict()
STOP_EVENT = threading.Event()

SERVER = None


# ============================================================
# ERRORS AND VALIDATION
# ============================================================

class APIError(Exception):

    def __init__(self, message, status=400):
        super().__init__(message)
        self.message = message
        self.status = status


def fail(message, status=400):
    raise APIError(message, status)


def monotonic():
    return time.monotonic()


def token():
    return secrets.token_urlsafe(32)


def identifier():
    return secrets.token_hex(16)


def digest(value):
    return hashlib.sha256(
        value.encode("utf-8")
    ).hexdigest()


def valid_token(value):
    return (
        isinstance(value, str)
        and re.fullmatch(
            r"[A-Za-z0-9_-]{43}", value
        ) is not None
    )


def require_token(value):
    if not valid_token(value):
        fail("Invalid or missing session capability.", 401)
    return value


def text_value(value, name, limit, required=True):

    if not isinstance(value, str):
        fail(f"{name} must be text.")

    value = unicodedata.normalize("NFC", value).strip()

    if len(value) > limit:
        fail(f"{name} is too long (maximum {limit}).")

    if required and not value:
        fail(f"{name} cannot be empty.")

    if any(
        unicodedata.category(c) in ("Cc", "Cs")
        and c not in "\n\t"
        for c in value
    ):
        fail(f"{name} contains invalid characters.")

    return value


def validate_pin(value):

    if not isinstance(value, str):
        fail("Enter a six-digit game PIN.")

    if not re.fullmatch(r"[0-9]{6}", value):
        fail("Enter a six-digit game PIN.")

    return value


def validate_quiz(raw):

    if not isinstance(raw, dict):
        fail("Invalid quiz.")

    title = text_value(
        raw.get("title", ""),
        "Quiz title",
        100
    )

    description = text_value(
        raw.get("description", ""),
        "Description",
        500,
        False
    )

    theme = raw.get("theme", "purple")

    if not isinstance(theme, str) or theme not in THEMES:
        theme = "purple"

    questions = raw.get("questions")

    if not isinstance(questions, list):
        fail("Questions must be a list.")

    if not 1 <= len(questions) <= MAX_QUESTIONS:
        fail(
            f"A quiz needs 1–{MAX_QUESTIONS} questions."
        )

    cleaned = []

    for index, question in enumerate(questions, 1):

        if not isinstance(question, dict):
            fail(f"Question {index} is invalid.")

        prompt = text_value(
            question.get("text", ""),
            f"Question {index}",
            300
        )

        answers = question.get("answers")

        if not isinstance(answers, list) or len(answers) != 4:
            fail(
                f"Question {index} needs four answers."
            )

        answers = [
            text_value(
                answer,
                f"Question {index}, answer {i + 1}",
                200
            )
            for i, answer in enumerate(answers)
        ]

        if len({a.casefold() for a in answers}) != 4:
            fail(
                f"Question {index} has duplicate answers."
            )

        correct = question.get("correct")

        if type(correct) is not int or not 0 <= correct <= 3:
            fail(
                f"Question {index} needs a correct answer."
            )

        seconds = question.get("time", 20)

        if type(seconds) is not int or seconds not in TIME_LIMITS:
            fail(
                f"Question {index} has an invalid time limit."
            )

        cleaned.append({
            "text": prompt,
            "answers": answers,
            "correct": correct,
            "time": seconds
        })

    return {
        "title": title,
        "description": description,
        "theme": theme,
        "questions": cleaned
    }


# ============================================================
# BOUNDED RATE LIMITING
# ============================================================

def rate_limit(key, capacity, period):
    """
    Token bucket.
    Must be called while holding LOCK.

    Uses the transport peer address, not arbitrary forwarded
    headers supplied by internet clients.

    Render may place many users behind a shared proxy address,
    so broad IP limits are combined with tighter room/session
    limits.
    """

    current = monotonic()

    entry = RATE_LIMITS.get(key)

    if entry is None:

        if len(RATE_LIMITS) >= MAX_RATE_KEYS:

            # Remove expired entries first.
            stale = [
                k for k, v in RATE_LIMITS.items()
                if current - v[1] > 600
            ]

            for old_key in stale[:1000]:
                RATE_LIMITS.pop(old_key, None)

        if len(RATE_LIMITS) >= MAX_RATE_KEYS:
            fail("Server is busy. Try again shortly.", 503)

        available = float(capacity)
        previous = current

    else:
        available, previous = entry

    available = min(
        float(capacity),
        available + (
            current - previous
        ) * capacity / period
    )

    if available < 1:

        RATE_LIMITS[key] = (available, current)
        RATE_LIMITS.move_to_end(key)

        fail(
            "Too many requests. Wait a moment and retry.",
            429
        )

    RATE_LIMITS[key] = (available - 1, current)
    RATE_LIMITS.move_to_end(key)


# ============================================================
# ROOM MANAGEMENT
# ============================================================

def remove_room(pin):

    room = ROOMS.pop(pin, None)

    if room:
        HOST_INDEX.pop(room["hostHash"], None)


def expire_rooms():

    current = monotonic()

    for pin, room in list(ROOMS.items()):

        age = current - room["created"]
        idle = current - room["lastActivity"]

        finished = room["phase"] in ("finished", "ended")

        expired = (
            age >= ROOM_MAX_AGE
            or idle >= ROOM_IDLE_TTL
            or (
                finished
                and current - room["finishedAt"] >= FINISHED_TTL
            )
        )

        if expired:
            remove_room(pin)


def unique_pin():

    for _ in range(1000):

        pin = str(
            secrets.randbelow(900000) + 100000
        )

        if pin not in ROOMS:
            return pin

    fail("Unable to allocate a game PIN.", 503)


def create_room(payload, peer):

    rate_limit(("create-peer", peer), 12, 300)
    rate_limit(("create-global",), 30, 60)

    expire_rooms()

    if len(ROOMS) >= MAX_ROOMS:
        fail(
            "All game rooms are currently occupied. Try later.",
            503
        )

    quiz = validate_quiz(payload.get("quiz"))

    host_capability = token()
    host_hash = digest(host_capability)

    pin = unique_pin()
    current = monotonic()

    room = {
        "id": identifier(),
        "pin": pin,
        "hostHash": host_hash,
        "quiz": quiz,
        "phase": "lobby",
        "index": -1,
        "questionId": None,
        "started": 0.0,
        "deadline": 0.0,
        "created": current,
        "lastActivity": current,
        "finishedAt": 0.0,
        "revision": 1,
        "players": {},
        "playerIndex": {},
        "answers": {},
        "results": {}
    }

    ROOMS[pin] = room
    HOST_INDEX[host_hash] = pin

    return {
        "hostCapability": host_capability,
        "state": host_view(room)
    }


def authenticate_host(capability):

    require_token(capability)

    hashed = digest(capability)

    pin = HOST_INDEX.get(hashed)
    room = ROOMS.get(pin)

    if room is None:
        fail(
            "Host session expired or server restarted. "
            "Create a new game.",
            401
        )

    if not hmac.compare_digest(
        room["hostHash"], hashed
    ):
        fail("Host authorization failed.", 403)

    rate_limit(("host", hashed), 180, 60)

    room["lastActivity"] = monotonic()

    return room


def authenticate_player(payload):

    pin = validate_pin(payload.get("pin"))
    capability = require_token(payload.get("capability"))

    room = ROOMS.get(pin)

    if room is None:
        fail(
            "This game no longer exists. Ask the host for a new PIN.",
            404
        )

    if payload.get("gameId") != room["id"]:
        fail("This game session has expired.", 401)

    hashed = digest(capability)

    player_id = room["playerIndex"].get(hashed)
    player = room["players"].get(player_id)

    if player is None:
        fail(
            "Player session expired or removed. Join again.",
            401
        )

    if not hmac.compare_digest(
        player["capHash"], hashed
    ):
        fail("Player authorization failed.", 401)

    rate_limit(("player", hashed), 150, 60)

    player["lastSeen"] = monotonic()
    room["lastActivity"] = monotonic()

    return room, player


def join_room(payload, peer):

    rate_limit(("join-peer", peer), 120, 60)
    rate_limit(("join-global",), 300, 60)

    pin = validate_pin(payload.get("pin"))

    rate_limit(("pin-attempt", peer, pin), 120, 60)

    room = ROOMS.get(pin)

    if room is None:

        rate_limit(("bad-pin-peer", peer), 20, 60)

        fail(
            "Game not found. Check the PIN or ask the host "
            "whether the server restarted.",
            404
        )

    if room["phase"] != "lobby":
        fail(
            "This game has started. Existing players can reconnect.",
            409
        )

    rate_limit(("join-room", room["id"]), 150, 60)

    if len(room["players"]) >= MAX_PLAYERS:
        fail("This game is full.", 409)

    nickname = text_value(
        payload.get("nickname", ""),
        "Nickname",
        24
    )

    nickname = " ".join(nickname.split())

    if not nickname:
        fail("Enter a nickname.")

    if any(
        p["nickname"].casefold() == nickname.casefold()
        for p in room["players"].values()
    ):
        fail("That nickname is already taken.", 409)

    capability = token()
    hashed = digest(capability)
    player_id = identifier()
    current = monotonic()

    room["players"][player_id] = {
        "id": player_id,
        "capHash": hashed,
        "nickname": nickname,
        "score": 0,
        "correctCount": 0,
        "streak": 0,
        "joined": current,
        "lastSeen": current
    }

    room["playerIndex"][hashed] = player_id
    room["lastActivity"] = current
    room["revision"] += 1

    return {
        "session": {
            "pin": pin,
            "gameId": room["id"],
            "capability": capability,
            "nickname": nickname
        }
    }


# ============================================================
# GAME ENGINE
# ============================================================

def question(room):

    index = room["index"]

    if 0 <= index < len(room["quiz"]["questions"]):
        return room["quiz"]["questions"][index]

    return None


def change_phase(room, phase):

    room["phase"] = phase
    room["revision"] += 1

    if phase in ("finished", "ended"):
        room["finishedAt"] = monotonic()


def start_question(room, index):

    room["index"] = index
    room["questionId"] = identifier()

    room["answers"] = {}
    room["results"] = {}

    room["started"] = monotonic()

    room["deadline"] = (
        room["started"] + question(room)["time"]
    )

    change_phase(room, "question")


def tick(room):

    if (
        room["phase"] == "question"
        and monotonic() >= room["deadline"]
    ):
        change_phase(room, "closed")


def reveal(room):

    if room["phase"] != "closed":
        fail("Close answering before revealing.", 409)

    current_question = question(room)

    for player_id, player in room["players"].items():

        submission = room["answers"].get(player_id)

        selected = (
            submission["choice"]
            if submission else None
        )

        correct = (
            selected == current_question["correct"]
        )

        points = 0

        if correct:

            elapsed = submission["elapsed"]

            ratio = max(
                0.0,
                min(
                    1.0,
                    1.0 - elapsed / current_question["time"]
                )
            )

            points = 500 + round(500 * ratio)

            player["score"] += points
            player["correctCount"] += 1
            player["streak"] += 1

        else:
            player["streak"] = 0

        room["results"][player_id] = {
            "selected": selected,
            "correct": correct,
            "points": points
        }

    change_phase(room, "reveal")


def submit_answer(room, player, payload):

    tick(room)

    if payload.get("questionId") != room["questionId"]:
        fail("This question is no longer active.", 409)

    player_id = player["id"]

    # Retrying an accepted submission is safe.
    if player_id in room["answers"]:
        return {
            "accepted": True,
            "selected": room["answers"][player_id]["choice"]
        }

    if room["phase"] != "question":
        fail("Answering is closed.", 409)

    choice = payload.get("choice")

    if type(choice) is not int or not 0 <= choice <= 3:
        fail("Invalid answer.")

    received = monotonic()

    if received >= room["deadline"]:
        change_phase(room, "closed")
        fail("Time is up.", 409)

    room["answers"][player_id] = {
        "choice": choice,
        "elapsed": max(
            0.0,
            received - room["started"]
        )
    }

    room["revision"] += 1

    if len(room["answers"]) == len(room["players"]):
        change_phase(room, "closed")

    # No correctness or scoring information before reveal.
    return {
        "accepted": True,
        "selected": choice
    }


def ranking(room):

    ordered = sorted(
        room["players"].values(),
        key=lambda p: (
            -p["score"],
            -p["correctCount"],
            p["joined"],
            p["id"]
        )
    )

    result = []
    previous = None
    rank = 0

    for position, player in enumerate(ordered, 1):

        key = (
            player["score"],
            player["correctCount"]
        )

        if key != previous:
            rank = position

        previous = key

        result.append({
            "id": player["id"],
            "nickname": player["nickname"],
            "score": player["score"],
            "correctCount": player["correctCount"],
            "rank": rank
        })

    return result


def host_action(room, payload):

    tick(room)

    if payload.get("gameId") != room["id"]:
        fail("Game session has changed.", 409)

    action = payload.get("action")
    phase = room["phase"]

    if not isinstance(action, str):
        fail("Invalid host action.")

    # Reject stale controls from a previous question.
    if action in ("close", "reveal", "leaderboard", "next"):

        if payload.get("questionId") != room["questionId"]:
            fail("The game has advanced.", 409)

    if action == "start":

        if phase != "lobby":
            fail("Game has already started.", 409)

        if not room["players"]:
            fail("At least one player must join.")

        start_question(room, 0)

    elif action == "close":

        if phase != "question":
            fail("Answering is already closed.", 409)

        change_phase(room, "closed")

    elif action == "reveal":
        reveal(room)

    elif action == "leaderboard":

        if phase != "reveal":
            fail("Reveal the answer first.", 409)

        change_phase(room, "leaderboard")

    elif action == "next":

        if phase != "leaderboard":
            fail("Show the leaderboard first.", 409)

        next_index = room["index"] + 1

        if next_index >= len(room["quiz"]["questions"]):
            change_phase(room, "finished")
        else:
            start_question(room, next_index)

    elif action == "remove":

        if phase != "lobby":
            fail("Players can only be removed in the lobby.")

        player_id = payload.get("playerId")

        if not isinstance(player_id, str):
            fail("Invalid player identifier.")

        player = room["players"].pop(player_id, None)

        if player is None:
            fail("Player not found.", 404)

        room["playerIndex"].pop(player["capHash"], None)
        room["revision"] += 1

    elif action == "end":

        if phase in ("finished", "ended"):
            fail("Game is already over.", 409)

        change_phase(room, "ended")

    else:
        fail("Unknown host action.")

    room["lastActivity"] = monotonic()

    return host_view(room)


# ============================================================
# SAFE STATE SERIALIZATION
# ============================================================

def common_view(room):

    tick(room)

    current_question = question(room)

    state = {
        "gameId": room["id"],
        "pin": room["pin"],
        "title": room["quiz"]["title"],
        "phase": room["phase"],
        "index": room["index"],
        "total": len(room["quiz"]["questions"]),
        "questionId": room["questionId"],
        "revision": room["revision"],
        "playerCount": len(room["players"]),
        "answerCount": len(room["answers"]),
        "remaining": (
            max(0.0, room["deadline"] - monotonic())
            if room["phase"] == "question"
            else 0.0
        )
    }

    if current_question is not None:

        # Explicit allowlist: never serialize raw question objects.
        state["question"] = {
            "text": current_question["text"],
            "answers": list(current_question["answers"]),
            "time": current_question["time"]
        }

    if room["phase"] in (
        "reveal", "leaderboard", "finished"
    ) and current_question is not None:

        state["correctIndex"] = current_question["correct"]

    return state


def host_view(room):

    state = common_view(room)
    current = monotonic()

    state["players"] = [
        {
            "id": p["id"],
            "nickname": p["nickname"],
            "connected": current - p["lastSeen"] < 15,
            "score": p["score"]
        }
        for p in room["players"].values()
    ]

    if room["phase"] in (
        "reveal", "leaderboard", "finished"
    ):

        distribution = [0, 0, 0, 0]

        for answer in room["answers"].values():
            distribution[answer["choice"]] += 1

        state["distribution"] = distribution
        state["leaderboard"] = ranking(room)

    return state


def player_view(room, player):

    state = common_view(room)

    submission = room["answers"].get(player["id"])

    state["me"] = {
        "id": player["id"],
        "nickname": player["nickname"],
        "score": player["score"],
        "correctCount": player["correctCount"],
        "streak": player["streak"],
        "answered": submission is not None,
        "selected": (
            submission["choice"] if submission else None
        )
    }

    if room["phase"] in (
        "reveal", "leaderboard", "finished"
    ):

        state["result"] = room["results"].get(player["id"])

    if room["phase"] in ("leaderboard", "finished"):

        state["leaderboard"] = ranking(room)

        for entry in state["leaderboard"]:

            if entry["id"] == player["id"]:
                state["me"]["rank"] = entry["rank"]
                break

    return state


# ============================================================
# EMBEDDED HTML / CSS / JAVASCRIPT
# ============================================================

HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport"
      content="width=device-width,initial-scale=1">
<meta name="theme-color" content="#46178f">
<meta name="referrer" content="no-referrer">
<title>QuizRush Live Cloud</title>
<style>
:root {
    --purple:#46178f;
    --dark:#2d095f;
    --light:#7138cc;
    --bg:#f5f3fa;
    --text:#211b30;
    --muted:#756d83;
    --border:#e7e2ee;
    --red:#e21b3c;
    --blue:#1368ce;
    --yellow:#d89e00;
    --green:#26890c;
    --shadow:0 8px 30px rgba(45,22,80,.12);
}
* {box-sizing:border-box}
html {min-height:100%}
body {
    margin:0;
    min-height:100vh;
    background:var(--bg);
    color:var(--text);
    font-family:system-ui,-apple-system,BlinkMacSystemFont,
        "Segoe UI",sans-serif;
}
button,input,textarea,select {font:inherit}
button {
    cursor:pointer;
    border:0;
    font-weight:800;
    transition:transform .12s,opacity .12s;
}
button:hover:not(:disabled) {transform:translateY(-2px)}
button:active:not(:disabled) {transform:translateY(1px)}
button:disabled {opacity:.5;cursor:default}
button:focus-visible,input:focus-visible,
textarea:focus-visible,select:focus-visible {
    outline:3px solid #b78cff;
    outline-offset:3px;
}
[hidden] {display:none!important}
h1,h2,h3,p {margin-top:0;overflow-wrap:anywhere}
h1,h2,h3 {letter-spacing:-.035em}
p {line-height:1.6}
a {color:inherit}
.topbar {
    padding:15px 4%;
    background:white;
    border-bottom:1px solid var(--border);
    display:flex;
    justify-content:space-between;
    align-items:center;
    flex-wrap:wrap;
    gap:12px;
}
.brand {
    color:var(--purple);
    background:none;
    font-size:29px;
    font-weight:950;
    letter-spacing:-1.8px;
}
.brand span {color:#a05cf5}
.live {
    font-size:10px;
    letter-spacing:1px;
    background:#eee5ff;
    color:var(--purple);
    border-radius:6px;
    padding:5px 8px;
    vertical-align:middle;
}
.container {
    width:min(1180px,92%);
    margin:28px auto 50px;
}
.panel {
    background:white;
    border:1px solid var(--border);
    border-radius:18px;
    padding:25px;
    margin-bottom:20px;
    box-shadow:var(--shadow);
}
.hero {
    background:linear-gradient(125deg,#35106e,#7138cc);
    color:white;
    border-radius:24px;
    padding:42px;
    margin-bottom:25px;
    box-shadow:var(--shadow);
    position:relative;
    overflow:hidden;
    isolation:isolate;
}
.hero:before,.hero:after {
    content:"";
    position:absolute;
    background:rgba(255,255,255,.08);
    z-index:-1;
}
.hero:before {
    width:280px;height:280px;
    right:-50px;top:-80px;
    border-radius:45px;
    transform:rotate(35deg);
}
.hero:after {
    width:250px;height:250px;
    right:200px;bottom:-170px;
    border-radius:50%;
}
.hero h1 {
    font-size:clamp(36px,6vw,65px);
    line-height:1.05;
    margin:15px 0;
}
.hero p {color:#e8dcff;max-width:700px}
.eyebrow {
    text-transform:uppercase;
    letter-spacing:2px;
    font-size:12px;
    font-weight:850;
}
.muted {color:var(--muted)}
.small {font-size:13px}
.center {text-align:center}
.actions {
    display:flex;
    align-items:center;
    gap:10px;
    flex-wrap:wrap;
}
.btn {
    min-height:44px;
    padding:12px 18px;
    border-radius:10px;
}
.primary {
    background:var(--purple);
    color:white;
    box-shadow:0 4px 0 var(--dark);
}
.secondary {background:#eee8f8;color:var(--purple)}
.white {
    background:white;
    color:var(--purple);
    box-shadow:0 4px 0 rgba(0,0,0,.15);
}
.danger {background:#ffedf0;color:#bd1633}
.success {
    background:var(--green);
    color:white;
    box-shadow:0 4px 0 #175807;
}
.outline {
    background:transparent;
    color:var(--text);
    border:1px solid var(--border);
}
.large {min-height:56px;font-size:18px}
.full {width:100%}
.section-header {
    display:flex;
    justify-content:space-between;
    align-items:center;
    flex-wrap:wrap;
    gap:14px;
    margin-bottom:20px;
}
.section-header h1,.section-header h2,
.section-header h3,.section-header p {margin-bottom:4px}
.grid {
    display:grid;
    grid-template-columns:repeat(auto-fill,minmax(265px,1fr));
    gap:20px;
}
.quiz-card {
    border-radius:18px;
    overflow:hidden;
    background:white;
    border:1px solid var(--border);
    box-shadow:var(--shadow);
    display:flex;
    flex-direction:column;
}
.cover {
    height:145px;
    display:grid;
    place-items:center;
    font-size:64px;
}
.card-body {
    padding:22px;
    flex:1;
    display:flex;
    flex-direction:column;
}
.card-body h3 {font-size:22px;margin-bottom:8px}
.card-body p {font-size:14px;color:var(--muted)}
.card-body .actions {margin-top:auto}
.tag {
    display:inline-block;
    background:#f1edf8;
    color:#64547e;
    border-radius:7px;
    padding:6px 10px;
    font-size:12px;
    font-weight:750;
    margin-bottom:15px;
}
input,textarea,select {
    width:100%;
    padding:12px 14px;
    border:1px solid #dcd5e6;
    border-radius:9px;
    background:white;
    color:var(--text);
}
textarea {min-height:90px;resize:vertical}
label {
    display:block;
    font-weight:750;
    font-size:14px;
    margin-bottom:8px;
}
.field {margin-bottom:20px}
.editor-layout {
    display:grid;
    grid-template-columns:250px minmax(0,1fr);
    gap:20px;
    align-items:start;
}
.question-list {
    display:flex;
    flex-direction:column;
    gap:8px;
    max-height:55vh;
    overflow:auto;
    margin:15px 0;
}
.question-tab {
    padding:12px;
    border-radius:9px;
    background:#f5f1fa;
    color:var(--text);
    text-align:left;
    border:2px solid transparent;
    overflow:hidden;
    text-overflow:ellipsis;
    white-space:nowrap;
}
.question-tab.active {
    border-color:var(--purple);
    background:#eee5ff;
    color:var(--purple);
}
.answer-editor,.answer-grid {
    display:grid;
    grid-template-columns:1fr 1fr;
    gap:14px;
}
.answer-edit {
    color:white;
    border-radius:12px;
    padding:15px;
}
.answer-edit input[type=text] {
    margin:12px 0;
    border:0;
}
.answer-edit label {
    display:flex;
    align-items:center;
    gap:8px;
    margin:0;
}
.answer-edit input[type=radio] {
    width:20px;height:20px;
    accent-color:#222;
}
.color-0 {background:var(--red)}
.color-1 {background:var(--blue)}
.color-2 {background:var(--yellow)}
.color-3 {background:var(--green)}
.notice {
    padding:15px 18px;
    border-radius:12px;
    background:#eee8f8;
    color:var(--purple);
    line-height:1.6;
    font-size:14px;
    margin:15px 0;
    overflow-wrap:anywhere;
}
.error {
    background:#ffedf0;
    color:#a71830;
    padding:14px;
    border-radius:10px;
    margin:12px 0;
    overflow-wrap:anywhere;
}
.stage {
    min-height:calc(100vh - 75px);
    background:radial-gradient(circle at top,#7538c6,#35106e);
    color:white;
    padding:25px 4% 45px;
}
.stage-inner {max-width:1200px;margin:auto}
.stage .notice {
    background:rgba(255,255,255,.13);
    color:white;
}
.stage-top {
    display:flex;
    justify-content:space-between;
    align-items:center;
    flex-wrap:wrap;
    gap:14px;
    margin-bottom:24px;
}
.stage-top h2 {margin:0}
.glass {
    padding:22px;
    border-radius:16px;
    background:rgba(255,255,255,.13);
    border:1px solid rgba(255,255,255,.15);
}
.pin-card {
    background:white;
    color:var(--text);
    padding:28px 20px;
    border-radius:20px;
    max-width:850px;
    margin:25px auto;
    box-shadow:0 8px 0 rgba(0,0,0,.15);
}
.pin {
    font-size:clamp(50px,12vw,105px);
    font-weight:950;
    letter-spacing:.08em;
    color:var(--purple);
    font-variant-numeric:tabular-nums;
}
.join-url {
    font-size:clamp(16px,3vw,25px);
    font-weight:800;
    overflow-wrap:anywhere;
    margin:15px 0;
}
.player-cloud {
    display:flex;
    flex-wrap:wrap;
    justify-content:center;
    gap:12px;
    margin:25px 0;
}
.player-chip {
    background:rgba(255,255,255,.16);
    border-radius:10px;
    padding:12px 15px;
    display:flex;
    align-items:center;
    gap:8px;
    font-weight:800;
    overflow-wrap:anywhere;
    max-width:100%;
}
.player-chip button {
    color:white;
    background:rgba(0,0,0,.2);
    border-radius:6px;
    padding:4px 8px;
}
.dot {
    width:9px;height:9px;
    background:#83f58b;
    border-radius:50%;
    flex-shrink:0;
}
.dot.offline {background:#ffb85c}
.question-box {
    background:white;
    color:var(--text);
    padding:28px;
    border-radius:17px;
    text-align:center;
    margin:20px 0;
    min-height:115px;
    display:grid;
    place-items:center;
    box-shadow:0 6px 0 rgba(0,0,0,.16);
}
.question-box h2 {
    font-size:clamp(24px,4vw,39px);
    margin:0;
}
.answer-tile {
    color:white;
    min-height:115px;
    border-radius:12px;
    padding:22px;
    display:flex;
    align-items:center;
    gap:15px;
    font-size:clamp(18px,3vw,26px);
    font-weight:800;
    box-shadow:inset 0 -6px 0 rgba(0,0,0,.18);
    text-align:left;
    overflow-wrap:anywhere;
    min-width:0;
}
.answer-tile span:last-child {min-width:0}
.answer-tile.correct {outline:4px solid white}
.answer-tile.dim {opacity:.35}
.answer-tile.selected {outline:4px solid #e5c8ff}
.symbol {font-size:34px;flex-shrink:0}
.timer-row {
    display:flex;
    justify-content:space-between;
    align-items:center;
    gap:15px;
    flex-wrap:wrap;
    margin:25px 0;
}
.timer {
    --remaining:100%;
    width:88px;height:88px;
    border-radius:50%;
    display:grid;
    place-items:center;
    background:conic-gradient(
        white var(--remaining),
        rgba(255,255,255,.18) 0
    );
}
.timer-inner {
    width:74px;height:74px;
    border-radius:50%;
    background:#4b1b8d;
    display:grid;
    place-items:center;
    font-size:30px;
    font-weight:950;
    font-variant-numeric:tabular-nums;
}
.timer.urgent {
    background:conic-gradient(
        #ff6b81 var(--remaining),
        rgba(255,255,255,.18) 0
    );
}
.counter {font-size:35px;font-weight:950}
.progress {
    height:8px;
    background:rgba(255,255,255,.18);
    border-radius:8px;
    overflow:hidden;
    margin-bottom:18px;
}
.progress div {height:100%;background:#d9bcff}
.controls {
    display:flex;
    justify-content:center;
    gap:12px;
    flex-wrap:wrap;
    margin:25px 0;
}
.distribution {
    display:grid;
    grid-template-columns:repeat(4,1fr);
    gap:15px;
    height:200px;
    margin:25px 0;
}
.bar-column {
    display:flex;
    flex-direction:column;
    align-items:center;
    justify-content:end;
    gap:7px;
}
.bar {
    width:75%;
    max-width:120px;
    border-radius:9px 9px 3px 3px;
    min-height:5px;
}
.ranking {max-width:850px;margin:20px auto}
.rank-row {
    display:grid;
    grid-template-columns:50px minmax(0,1fr) auto;
    gap:14px;
    align-items:center;
    background:rgba(255,255,255,.13);
    border-radius:12px;
    padding:18px;
    margin-bottom:9px;
    font-size:20px;
    font-weight:800;
}
.rank-row.first {background:white;color:var(--purple)}
.rank-row.me {outline:3px solid #cdb1ff}
.rank-name {overflow-wrap:anywhere}
.rank-score {white-space:nowrap}
.podium {
    display:flex;
    justify-content:center;
    align-items:end;
    gap:12px;
    max-width:700px;
    margin:35px auto;
}
.podium-place {flex:1;min-width:0;text-align:center}
.podium-name {
    overflow-wrap:anywhere;
    font-size:clamp(15px,3vw,23px);
    font-weight:900;
    margin:10px 0;
}
.podium-block {
    border-radius:14px 14px 4px 4px;
    padding:18px 8px;
    display:grid;
    place-content:center;
    gap:8px;
}
.gold {background:#ffce43;color:#563800;height:180px}
.silver {background:#dce3f0;color:#35445f;height:140px}
.bronze {background:#e6a16d;color:#582d10;height:110px}
.join-shell {width:min(460px,94%);margin:25px auto}
.join-brand {
    font-size:43px;
    font-weight:950;
    letter-spacing:-2px;
    text-align:center;
    margin-bottom:25px;
}
.join-brand span {color:#c5a3ff}
.join-panel {
    background:white;
    color:var(--text);
    padding:28px;
    border-radius:20px;
    box-shadow:0 15px 60px rgba(0,0,0,.25);
}
.join-panel input {
    min-height:54px;
    font-size:18px;
    text-align:center;
    font-weight:750;
}
.pin-input {letter-spacing:5px;font-size:26px!important}
.player-shell {width:min(820px,100%);margin:auto}
.player-top {
    display:flex;
    justify-content:space-between;
    align-items:center;
    gap:12px;
    margin-bottom:18px;
}
.player-top strong {overflow-wrap:anywhere}
.score-pill {
    background:rgba(0,0,0,.2);
    border-radius:10px;
    padding:9px 15px;
    text-align:center;
    flex-shrink:0;
}
.score-pill small {display:block;opacity:.75}
.score-pill strong {font-size:24px}
.wait-screen {text-align:center;padding:45px 15px}
.wait-screen h1 {font-size:clamp(30px,6vw,48px)}
.big-icon {font-size:80px;margin:15px 0}
.loader {
    width:45px;height:45px;
    border:5px solid rgba(255,255,255,.2);
    border-top-color:white;
    border-radius:50%;
    margin:28px auto;
    animation:spin 1s linear infinite;
}
@keyframes spin {to {transform:rotate(360deg)}}
.feedback {
    text-align:center;
    border-radius:20px;
    padding:35px 20px;
    margin:25px 0;
    background:rgba(255,255,255,.14);
}
.feedback.good {background:#1e7410}
.feedback.bad {background:#a61b36}
.feedback h1 {font-size:clamp(34px,7vw,60px)}
.points {font-size:clamp(38px,8vw,66px);font-weight:950}
.connection {
    position:fixed;
    bottom:12px;right:12px;
    z-index:50;
    padding:8px 13px;
    border-radius:9px;
    background:#25143e;
    color:white;
    font-size:12px;
}
.connection.warning {background:#a65d00}
.toast {
    position:fixed;
    bottom:30px;left:50%;
    transform:translateX(-50%);
    background:#25143e;
    color:white;
    padding:15px 22px;
    border-radius:12px;
    max-width:90%;
    z-index:100;
    text-align:center;
    box-shadow:var(--shadow);
}
.empty {
    grid-column:1/-1;
    padding:45px 20px;
    border:2px dashed var(--border);
    border-radius:18px;
    text-align:center;
    background:white;
}
footer {
    padding:20px;
    text-align:center;
    color:var(--muted);
    font-size:13px;
}
@media(max-width:760px) {
    .editor-layout {grid-template-columns:1fr}
    .question-list {max-height:200px}
    .hero {padding:30px 24px}
    .panel {padding:20px}
    .answer-tile {padding:16px;min-height:100px;gap:10px}
    .rank-row {
        font-size:17px;
        grid-template-columns:40px minmax(0,1fr) auto;
        padding:14px 12px;
    }
}
@media(max-width:450px) {
    .answer-editor {grid-template-columns:1fr}
    .answer-grid {gap:10px}
    .answer-tile {
        flex-direction:column;
        justify-content:center;
        text-align:center;
        font-size:17px;
        min-height:120px;
        padding:14px 10px;
    }
    .join-panel {padding:22px}
    .timer {width:74px;height:74px}
    .timer-inner {width:62px;height:62px;font-size:25px}
    .btn {padding:11px 15px}
    .symbol {font-size:28px}
}
@media(prefers-reduced-motion:reduce) {
    *,*:before,*:after {
        animation:none!important;
        transition:none!important;
    }
}

/* QuizRush lobby QR code */

.qr-join-card {
    display: flex;
    flex-direction: column;
    align-items: center;
    justify-content: center;
    gap: 12px;
    margin: 24px auto;
    padding: 20px;
    max-width: 350px;
    background: #ffffff;
    border: 1px solid #e7e2ee;
    border-radius: 16px;
}

.qr-join-heading {
    color: #46178f;
    font-size: 20px;
    font-weight: 900;
    margin: 0;
}

.qr-join-description {
    color: #756d83;
    font-size: 13px;
    line-height: 1.5;
    margin: 0;
    text-align: center;
}

.qr-canvas {
    display: block;
    width: min(100%, 280px);
    height: auto;
    aspect-ratio: 1 / 1;
    background: #ffffff;
    image-rendering: pixelated;
    image-rendering: crisp-edges;
}

.qr-fallback {
    color: #a71830;
    font-size: 13px;
    line-height: 1.5;
    text-align: center;
}

@media (max-width: 450px) {
    .qr-join-card {
        padding: 14px;
        margin: 18px auto;
    }

    .qr-canvas {
        width: min(100%, 240px);
    }
}

</style>
</head>
<body>

<header class="topbar" id="topbar">
    <button class="brand" id="brand">
        Quiz<span>Rush!</span>
        <span class="live">LIVE CLOUD</span>
    </button>
    <div class="actions">
        <button class="btn secondary" id="navJoin">Join game</button>
        <button class="btn primary" id="navHost">Quiz Studio</button>
    </div>
</header>

<main id="library" class="container" hidden>
    <section class="hero">
        <div class="eyebrow">Live multiplayer quiz platform</div>
        <h1>One host.<br>Everyone plays.</h1>
        <p>Create quizzes and challenge friends, students,
        family or colleagues from anywhere.</p>
        <div class="actions">
            <button class="btn white" id="createQuiz">
                + Create quiz
            </button>
            <button class="btn secondary" id="playSample">
                ▶ Host sample quiz
            </button>
        </div>
    </section>

    <section class="panel">
        <div class="section-header">
            <div>
                <h2>Your quiz studio</h2>
                <p class="muted">No account required.</p>
            </div>
            <div class="actions">
                <button class="btn secondary" id="importButton">
                    Import JSON
                </button>
                <button class="btn secondary" id="exportButton">
                    Export backup
                </button>
                <input type="file" id="importFile"
                       accept=".json,application/json" hidden>
            </div>
        </div>
        <div class="notice">
            Quizzes are stored in this browser only.
            Export a JSON backup to keep them safe or move them
            to another device. Live games disappear when the
            server restarts.
        </div>
        <details>
            <summary style="cursor:pointer;font-weight:750">
                How to host a game
            </summary>
            <ol style="line-height:1.9">
                <li>Create or select a quiz.</li>
                <li>Click Host live.</li>
                <li>Share the join link and six-digit PIN.</li>
                <li>Wait for players to join.</li>
                <li>Start the game.</li>
                <li>Reveal answers and show rankings.</li>
                <li>Continue until the final podium.</li>
            </ol>
            <p class="small muted">
                Players need internet access, but do not need
                to share your Wi-Fi network. Keep the host
                browser open. Free hosting can sleep or restart.
            </p>
        </details>
    </section>

    <section class="panel" id="resumePanel" hidden>
        <h3>Saved host session</h3>
        <div class="actions">
            <button class="btn primary" id="resumeHost">
                Resume live game
            </button>
            <button class="btn danger" id="forgetHost">
                Forget session
            </button>
        </div>
    </section>

    <div class="section-header">
        <div>
            <h2>My quizzes</h2>
            <p class="muted" id="quizCount"></p>
        </div>
        <input type="search" id="searchQuiz"
               placeholder="Search quizzes..."
               style="max-width:250px">
    </div>
    <div class="grid" id="quizGrid"></div>
</main>

<main id="editor" class="container" hidden>
    <div class="section-header">
        <div>
            <div class="eyebrow muted">Quiz Studio</div>
            <h1 id="editorTitle">Create quiz</h1>
        </div>
        <div class="actions">
            <button class="btn outline" id="cancelEditor">Cancel</button>
            <button class="btn primary" id="saveQuiz">Save quiz</button>
        </div>
    </div>
    <div class="error" id="editorError" hidden></div>

    <section class="panel">
        <div class="field">
            <label for="quizTitle">Quiz title</label>
            <input id="quizTitle" maxlength="100">
        </div>
        <div class="field">
            <label for="quizDescription">Description</label>
            <textarea id="quizDescription" maxlength="500"></textarea>
        </div>
        <div class="field">
            <label for="quizTheme">Cover theme</label>
            <select id="quizTheme">
                <option value="purple">🧠 General knowledge</option>
                <option value="blue">🌍 Geography</option>
                <option value="green">🔬 Science</option>
                <option value="orange">⚡ Entertainment</option>
                <option value="pink">🎮 Gaming</option>
                <option value="dark">🚀 Technology</option>
            </select>
        </div>
    </section>

    <div class="editor-layout">
        <aside class="panel">
            <h3>Questions</h3>
            <div id="questionList" class="question-list"></div>
            <button class="btn primary full" id="addQuestion">
                + Add question
            </button>
        </aside>
        <section class="panel">
            <div class="section-header">
                <h2 id="questionHeading"></h2>
                <button class="btn danger" id="deleteQuestion">
                    Delete
                </button>
            </div>
            <div class="field">
                <label for="questionText">Question</label>
                <textarea id="questionText" maxlength="300"></textarea>
            </div>
            <div class="field">
                <label for="questionTime">Time limit</label>
                <select id="questionTime"></select>
            </div>
            <label>Answer choices</label>
            <p class="small muted">
                Enter four unique answers and mark the correct one.
            </p>
            <div class="answer-editor" id="answerEditor"></div>
            <div class="section-header" style="margin-top:20px">
                <div class="actions">
                    <button class="btn secondary" id="previousQuestion">
                        ← Previous
                    </button>
                    <button class="btn secondary" id="nextQuestion">
                        Next →
                    </button>
                </div>
                <button class="btn outline" id="duplicateQuestion">
                    Duplicate
                </button>
            </div>
        </section>
    </div>
</main>

<main id="join" class="stage" hidden>
    <div class="join-shell">
        <div class="join-brand">
            Quiz<span>Rush!</span>
            <div class="eyebrow">Live multiplayer</div>
        </div>
        <section class="join-panel">
            <h2 class="center">Join a game</h2>
            <form id="joinForm">
                <div class="field">
                    <label for="pinInput">Game PIN</label>
                    <input id="pinInput" class="pin-input"
                           inputmode="numeric"
                           pattern="[0-9]{6}"
                           maxlength="6"
                           placeholder="000000"
                           autocomplete="off" required>
                </div>
                <div class="field">
                    <label for="nicknameInput">Nickname</label>
                    <input id="nicknameInput"
                           maxlength="24"
                           placeholder="Enter nickname" required>
                </div>
                <div id="joinError" class="error" hidden></div>
                <button class="btn primary large full" id="joinButton">
                    Enter game →
                </button>
            </form>
            <p class="small muted center" style="margin:20px 0 0">
                No account. No downloads. Just play.
            </p>
        </section>
        <div class="center small" style="margin-top:22px">
            If the service was asleep, the first connection
            may take a minute.
        </div>
    </div>
</main>

<main id="hostGame" class="stage" hidden>
    <div class="stage-inner" id="hostContent"></div>
</main>

<main id="playerGame" class="stage" hidden>
    <div class="player-shell" id="playerContent"></div>
</main>

<div class="toast" id="toast" role="status" hidden></div>
<div class="connection" id="connection">Ready</div>

<footer>
    QuizRush Live Cloud · Independent game rooms · Browser quiz storage
</footer>

<script nonce="__NONCE__">
"use strict";

// ==========================================================
// SHARED UTILITIES
// ==========================================================

const $ = id => document.getElementById(id);

const SYMBOLS = ["▲","◆","●","■"];
const LETTERS = ["A","B","C","D"];
const TIMES = [5,10,15,20,30,45,60,90,120];

const MAX_QUIZZES = 100;
const MAX_QUESTIONS = 60;
const MAX_IMPORT_BYTES = 2 * 1024 * 1024;

const LIBRARY_KEY = "quizrush_cloud_library_v1";
const HOST_KEY = "quizrush_cloud_host_v1";
const PLAYER_KEY = "quizrush_cloud_player_v1";

const THEMES = {
    purple:["🧠","linear-gradient(135deg,#46178f,#a05cf5)"],
    blue:["🌍","linear-gradient(135deg,#0756b1,#36b9e9)"],
    green:["🔬","linear-gradient(135deg,#087f5b,#69c34d)"],
    orange:["⚡","linear-gradient(135deg,#e65100,#ffbd39)"],
    pink:["🎮","linear-gradient(135deg,#a41375,#f06292)"],
    dark:["🚀","linear-gradient(135deg,#14213d,#4361ee)"]
};

function esc(value) {
    return String(value ?? "").replace(/[&<>"']/g,c=>({
        "&":"&amp;",
        "<":"&lt;",
        ">":"&gt;",
        '"':"&quot;",
        "'":"&#39;"
    })[c]);
}

function number(value) {
    return Number(value || 0).toLocaleString();
}

function clone(value) {
    return JSON.parse(JSON.stringify(value));
}

function localId() {
    const bytes = new Uint8Array(16);
    crypto.getRandomValues(bytes);
    return Array.from(bytes,b=>b.toString(16).padStart(2,"0")).join("");
}

function readStorage(key,fallback=null) {
    try {
        const raw = localStorage.getItem(key);
        return raw ? JSON.parse(raw) : fallback;
    } catch {
        return fallback;
    }
}

function writeStorage(key,value) {
    try {
        localStorage.setItem(key,JSON.stringify(value));
        return true;
    } catch {
        return false;
    }
}

function removeStorage(key) {
    try {
        localStorage.removeItem(key);
    } catch {}
}

let toastTimeout;

function toast(message) {
    clearTimeout(toastTimeout);
    $("toast").textContent = message;
    $("toast").hidden = false;
    toastTimeout = setTimeout(()=>{
        $("toast").hidden = true;
    },4500);
}

function connection(ok,message) {
    $("connection").textContent =
        message || (ok ? "● Connected" : "Reconnecting...");
    $("connection").classList.toggle("warning",!ok);
}

async function api(path,body={},capability=null,timeout=12000) {

    const controller = new AbortController();
    const timer = setTimeout(()=>controller.abort(),timeout);

    const headers = {
        "Content-Type":"application/json",
        "X-QuizRush-Request":"1"
    };

    if (capability) {
        headers["X-Host-Capability"] = capability;
    }

    try {
        const response = await fetch(path,{
            method:"POST",
            credentials:"omit",
            cache:"no-store",
            redirect:"error",
            headers,
            body:JSON.stringify(body),
            signal:controller.signal
        });

        let result;

        try {
            result = await response.json();
        } catch {
            throw new Error(
                "Server is waking up or returned an invalid response. Retry."
            );
        }

        if (!response.ok || !result.ok) {
            const error = new Error(
                result.error || "Request failed."
            );
            error.status = response.status;
            throw error;
        }

        return result;

    } catch(error) {

        if (error.name === "AbortError") {
            throw new Error(
                "Server response timed out. It may be waking up."
            );
        }

        if (error instanceof TypeError) {
            throw new Error(
                "Cannot reach the server. Check your internet connection."
            );
        }

        throw error;

    } finally {
        clearTimeout(timer);
    }
}

async function copyText(text) {
    try {
        await navigator.clipboard.writeText(text);
        toast("Copied to clipboard");
    } catch {
        prompt("Copy this invitation:",text);
    }
}

let screen = "";
let generation = 0;

function showScreen(name) {
    generation++;
    screen = name;

    ["library","editor","join","hostGame","playerGame"]
        .forEach(item=>{
            $(item).hidden = item !== name;
        });

    window.scrollTo(0,0);
}

function setError(id,message) {
    $(id).textContent = message;
    $(id).hidden = !message;
}

// ==========================================================
// SAMPLE QUIZ
// ==========================================================

function sampleQuiz() {

    const questions = [
        ["Which planet is known as the Red Planet?",
         ["Venus","Mars","Jupiter","Mercury"],1,20],

        ["What is the largest ocean on Earth?",
         ["Atlantic","Indian","Pacific","Arctic"],2,20],

        ["How many sides does a hexagon have?",
         ["Five","Seven","Eight","Six"],3,15],

        ["What is the chemical symbol for gold?",
         ["Au","Ag","Fe","Gd"],0,20],

        ["Which country is home to the Taj Mahal?",
         ["Egypt","India","Nepal","Thailand"],1,15],

        ["Which is the fastest land animal?",
         ["Lion","Ostrich","Cheetah","Horse"],2,15],

        ["What does HTML stand for?",
         ["HyperText Markup Language",
          "HighText Machine Language",
          "HyperTransfer Main Language",
          "Home Tool Markup Language"],0,30],

        ["How many bones are typically in an adult human body?",
         ["186","196","216","206"],3,20],

        ["Which gas do plants absorb during photosynthesis?",
         ["Oxygen","Carbon dioxide","Nitrogen","Hydrogen"],1,20],

        ["What is the square root of 144?",
         ["10","14","12","16"],2,15]
    ];

    return {
        id:"sample-trivia",
        title:"The Ultimate Trivia Challenge",
        description:"Ten questions covering science, geography and technology.",
        theme:"purple",
        questions:questions.map(q=>({
            text:q[0],
            answers:q[1],
            correct:q[2],
            time:q[3]
        }))
    };
}

// ==========================================================
// LOCAL QUIZ VALIDATION AND STORAGE
// ==========================================================

function checkedText(value,name,max,required=true) {

    if (typeof value !== "string") {
        throw new Error(name+" must be text.");
    }

    value = value.normalize("NFC").trim();

    if ((required && !value) || value.length > max) {
        throw new Error(name+" is empty or too long.");
    }

    return value;
}

function validateQuiz(raw) {

    if (!raw || typeof raw !== "object" || Array.isArray(raw)) {
        throw new Error("Invalid quiz object.");
    }

    if (!Array.isArray(raw.questions) ||
        raw.questions.length < 1 ||
        raw.questions.length > MAX_QUESTIONS) {
        throw new Error("A quiz needs 1–60 questions.");
    }

    const questions = raw.questions.map((q,i)=>{

        if (!q || typeof q !== "object") {
            throw new Error("Invalid question "+(i+1));
        }

        if (!Array.isArray(q.answers) || q.answers.length !== 4) {
            throw new Error("Question "+(i+1)+" needs four answers.");
        }

        const answers = q.answers.map(a=>
            checkedText(a,"Answer",200)
        );

        if (new Set(answers.map(a=>a.toLowerCase())).size !== 4) {
            throw new Error("Question "+(i+1)+" has duplicate answers.");
        }

        if (!Number.isInteger(q.correct) ||
            q.correct < 0 || q.correct > 3) {
            throw new Error("Mark the correct answer in question "+(i+1));
        }

        if (!TIMES.includes(q.time)) {
            throw new Error("Invalid question time limit.");
        }

        return {
            text:checkedText(q.text,"Question "+(i+1),300),
            answers,
            correct:q.correct,
            time:q.time
        };
    });

    return {
        id:typeof raw.id === "string" &&
           /^[A-Za-z0-9_-]{1,100}$/.test(raw.id)
           ? raw.id : localId(),

        title:checkedText(raw.title,"Quiz title",100),

        description:checkedText(
            raw.description ?? "",
            "Description",
            500,
            false
        ),

        theme:Object.hasOwn(THEMES,raw.theme)
            ? raw.theme : "purple",

        questions
    };
}

let quizzes = [];

function initializeLibrary() {

    const saved = readStorage(LIBRARY_KEY);

    if (saved === null) {
        quizzes = [sampleQuiz()];
        persistLibrary(quizzes);
        return;
    }

    try {

        if (!Array.isArray(saved) || saved.length > MAX_QUIZZES) {
            throw new Error("Invalid local quiz library.");
        }

        quizzes = saved.map(validateQuiz);

    } catch(error) {

        quizzes = [sampleQuiz()];

        toast(
            "Stored quizzes could not be read. " +
            "The sample quiz is available in memory."
        );
    }
}

function persistLibrary(updated) {

    quizzes = updated;

    if (!writeStorage(LIBRARY_KEY,updated)) {
        toast(
            "Browser storage is unavailable or full. " +
            "Export your quizzes before closing this page."
        );
        return false;
    }

    return true;
}

function exportLibrary() {

    const blob = new Blob(
        [JSON.stringify({
            format:"quizrush-cloud",
            version:1,
            quizzes
        },null,2)],
        {type:"application/json"}
    );

    const url = URL.createObjectURL(blob);
    const anchor = document.createElement("a");

    anchor.href = url;
    anchor.download = "quizrush-quizzes-backup.json";

    document.body.appendChild(anchor);
    anchor.click();
    anchor.remove();

    setTimeout(()=>URL.revokeObjectURL(url),1000);

    toast("Quiz backup exported");
}

async function importLibrary(file) {

    if (!file) return;

    try {

        if (file.size > MAX_IMPORT_BYTES) {
            throw new Error("Import file exceeds 2 MB.");
        }

        const raw = JSON.parse(await file.text());

        const items = Array.isArray(raw)
            ? raw
            : raw.quizzes;

        if (!Array.isArray(items) || items.length < 1) {
            throw new Error("No quizzes found in this JSON file.");
        }

        if (quizzes.length + items.length > MAX_QUIZZES) {
            throw new Error("Maximum 100 quizzes in the library.");
        }

        const imported = items.map(item=>({
            ...validateQuiz(item),
            id:localId()
        }));

        if (!confirm(
            "Import "+imported.length+" quiz(es)? Existing quizzes stay unchanged."
        )) return;

        const saved = persistLibrary([...quizzes,...imported]);

        renderLibrary();

        if (saved) toast("Quizzes imported successfully");

    } catch(error) {
        toast(error.message);

    } finally {
        $("importFile").value = "";
    }
}

$("exportButton").onclick = exportLibrary;
$("importButton").onclick = ()=>$("importFile").click();
$("importFile").onchange = e=>importLibrary(e.target.files[0]);

// ==========================================================
// QUIZ LIBRARY
// ==========================================================

let hostCapability = readStorage(HOST_KEY,"");

if (typeof hostCapability !== "string") hostCapability = "";

let hostState = null;
let playerSession = readStorage(PLAYER_KEY);
let playerState = null;

function renderLibrary() {

    $("resumePanel").hidden = !hostCapability;

    const search = $("searchQuiz").value.trim().toLowerCase();

    const filtered = quizzes.filter(q=>
        (q.title+" "+q.description).toLowerCase().includes(search)
    );

    $("quizCount").textContent =
        quizzes.length+" saved quiz"+(quizzes.length===1?"":"zes");

    $("quizGrid").innerHTML = filtered.length
        ? filtered.map((q,i)=>{

            const theme = THEMES[q.theme] || THEMES.purple;

            return `
                <article class="quiz-card">
                    <div class="cover" style="background:${theme[1]}">
                        ${theme[0]}
                    </div>
                    <div class="card-body">
                        <h3>${esc(q.title)}</h3>
                        <p>${esc(q.description || "Ready to play?")}</p>
                        <div>
                            <span class="tag">
                                ${q.questions.length} questions
                            </span>
                        </div>
                        <div class="actions">
                            <button class="btn primary"
                                data-action="host" data-index="${i}">
                                ▶ Host live
                            </button>
                            <button class="btn secondary"
                                data-action="edit" data-index="${i}">
                                Edit
                            </button>
                            <button class="btn secondary"
                                data-action="copy" data-index="${i}">
                                ⧉
                            </button>
                            <button class="btn danger"
                                data-action="delete" data-index="${i}">
                                ✕
                            </button>
                        </div>
                    </div>
                </article>`;
        }).join("")
        : `<div class="empty">
                <div style="font-size:48px">🎯</div>
                <h2>No quizzes found</h2>
                <p class="muted">Create a new quiz to get started.</p>
           </div>`;

    $("quizGrid").querySelectorAll("[data-action]")
        .forEach(button=>{

            button.onclick = ()=>{

                const q = filtered[Number(button.dataset.index)];

                switch(button.dataset.action) {

                    case "host":
                        createLobby(q);
                        break;

                    case "edit":
                        openEditor(q);
                        break;

                    case "copy":

                        if (quizzes.length >= MAX_QUIZZES) {
                            toast("Quiz library is full.");
                            return;
                        }

                        persistLibrary([
                            ...quizzes,
                            {
                                ...clone(q),
                                id:localId(),
                                title:(q.title+" (Copy)").slice(0,100)
                            }
                        ]);

                        renderLibrary();
                        break;

                    case "delete":

                        if (confirm('Delete "'+q.title+'"?')) {
                            persistLibrary(
                                quizzes.filter(item=>item.id!==q.id)
                            );
                            renderLibrary();
                        }

                        break;
                }
            };
        });
}

function openLibrary() {

    if (!confirmDiscard()) return;

    draft = null;
    showScreen("library");
    renderLibrary();
    connection(true,"Quiz Studio");
}

$("searchQuiz").oninput = renderLibrary;
$("createQuiz").onclick = ()=>openEditor();
$("playSample").onclick = ()=>createLobby(sampleQuiz());

$("forgetHost").onclick = ()=>{

    if (!confirm(
        "Forget this host session? You may lose control of its game."
    )) return;

    hostCapability = "";
    hostState = null;

    removeStorage(HOST_KEY);
    renderLibrary();
};

$("resumeHost").onclick = resumeHost;

// ==========================================================
// QUIZ EDITOR
// ==========================================================

let draft = null;
let originalDraft = "";
let questionIndex = 0;

function blankQuestion() {
    return {
        text:"",
        answers:["","","",""],
        correct:-1,
        time:20
    };
}

function openEditor(q=null) {

    if (!confirmDiscard()) return;

    draft = q ? clone(q) : {
        id:localId(),
        title:"",
        description:"",
        theme:"purple",
        questions:[blankQuestion()]
    };

    questionIndex = 0;

    $("editorTitle").textContent = q ? "Edit quiz" : "Create quiz";

    $("quizTitle").value = draft.title;
    $("quizDescription").value = draft.description;
    $("quizTheme").value = draft.theme;

    $("questionTime").innerHTML = TIMES.map(t=>
        `<option value="${t}">${t} seconds</option>`
    ).join("");

    originalDraft = JSON.stringify(draft);

    setError("editorError","");

    showScreen("editor");
    renderQuestion();
}

function syncEditor() {

    if (!draft || screen !== "editor") return;

    draft.title = $("quizTitle").value;
    draft.description = $("quizDescription").value;
    draft.theme = $("quizTheme").value;

    const q = draft.questions[questionIndex];

    q.text = $("questionText").value;
    q.time = Number($("questionTime").value);

    q.answers = [0,1,2,3].map(i=>$("answer"+i).value);

    const correct = document.querySelector(
        'input[name="correctAnswer"]:checked'
    );

    q.correct = correct ? Number(correct.value) : -1;
}

function confirmDiscard() {

    if (screen !== "editor" || !draft) return true;

    syncEditor();

    return JSON.stringify(draft) === originalDraft ||
        confirm("Discard unsaved quiz changes?");
}

function renderQuestionList() {

    $("questionList").innerHTML = draft.questions.map((q,i)=>`
        <button class="question-tab ${i===questionIndex?"active":""}"
                data-question="${i}">
            ${i+1}. ${esc(q.text || "Untitled question")}
        </button>
    `).join("");

    $("questionList").querySelectorAll("[data-question]")
        .forEach(button=>{
            button.onclick = ()=>selectQuestion(
                Number(button.dataset.question)
            );
        });
}

function renderQuestion() {

    const q = draft.questions[questionIndex];

    $("questionHeading").textContent =
        "Question "+(questionIndex+1)+" of "+draft.questions.length;

    $("questionText").value = q.text;
    $("questionTime").value = q.time;

    $("answerEditor").innerHTML = q.answers.map((a,i)=>`
        <div class="answer-edit color-${i}">
            <strong>${SYMBOLS[i]} Answer ${LETTERS[i]}</strong>
            <input type="text" id="answer${i}"
                   maxlength="200"
                   value="${esc(a)}"
                   placeholder="Enter answer">
            <label>
                <input type="radio" name="correctAnswer"
                       value="${i}" ${q.correct===i?"checked":""}>
                Correct answer
            </label>
        </div>
    `).join("");

    $("previousQuestion").disabled = questionIndex===0;

    $("nextQuestion").disabled =
        questionIndex===draft.questions.length-1;

    $("deleteQuestion").disabled = draft.questions.length===1;

    renderQuestionList();
}

function selectQuestion(index) {

    if (index<0 || index>=draft.questions.length) return;

    syncEditor();
    questionIndex = index;
    renderQuestion();
}

$("questionText").oninput = ()=>{

    if (!draft) return;

    draft.questions[questionIndex].text = $("questionText").value;
    renderQuestionList();
};

$("addQuestion").onclick = ()=>{

    if (draft.questions.length >= MAX_QUESTIONS) {
        toast("Maximum 60 questions per quiz.");
        return;
    }

    syncEditor();
    draft.questions.push(blankQuestion());
    questionIndex = draft.questions.length-1;
    renderQuestion();
};

$("duplicateQuestion").onclick = ()=>{

    if (draft.questions.length >= MAX_QUESTIONS) {
        toast("Maximum 60 questions per quiz.");
        return;
    }

    syncEditor();

    draft.questions.splice(
        questionIndex+1,0,
        clone(draft.questions[questionIndex])
    );

    questionIndex++;
    renderQuestion();
};

$("deleteQuestion").onclick = ()=>{

    if (draft.questions.length<=1) return;

    if (!confirm("Delete this question?")) return;

    syncEditor();

    draft.questions.splice(questionIndex,1);

    questionIndex = Math.min(
        questionIndex,draft.questions.length-1
    );

    renderQuestion();
};

$("previousQuestion").onclick = ()=>selectQuestion(questionIndex-1);
$("nextQuestion").onclick = ()=>selectQuestion(questionIndex+1);

$("cancelEditor").onclick = openLibrary;

$("saveQuiz").onclick = ()=>{

    try {

        syncEditor();

        const validated = validateQuiz(draft);

        const index = quizzes.findIndex(q=>q.id===validated.id);

        const updated = [...quizzes];

        if (index>=0) {
            updated[index] = validated;
        } else {

            if (updated.length>=MAX_QUIZZES) {
                throw new Error("Quiz library is full.");
            }

            updated.push(validated);
        }

        const saved = persistLibrary(updated);

        draft = null;

        showScreen("library");
        renderLibrary();

        if (saved) toast("Quiz saved on this device");

    } catch(error) {
        setError("editorError",error.message);
        $("editorError").scrollIntoView({block:"center"});
    }
};

window.addEventListener("beforeunload",event=>{

    if (screen==="editor" && draft) {

        syncEditor();

        if (JSON.stringify(draft)!==originalDraft) {
            event.preventDefault();
            event.returnValue = "";
        }
    }
});

// ==========================================================
// GAME PRESENTATION HELPERS
// ==========================================================

let timerDeadline = 0;
let timerTotal = 20;

function timerHTML() {
    return `
        <div class="timer" id="timerCircle">
            <div class="timer-inner" id="timerNumber">--</div>
        </div>`;
}

function syncTimer(remaining,total) {
    timerDeadline = performance.now()+Math.max(0,remaining)*1000;
    timerTotal = Math.max(1,total);
    paintTimer();
}

function paintTimer() {

    const circle = $("timerCircle");
    const label = $("timerNumber");

    if (!circle || !label) return;

    const remaining = Math.max(
        0,(timerDeadline-performance.now())/1000
    );

    label.textContent = Math.ceil(remaining);

    circle.style.setProperty(
        "--remaining",
        Math.min(100,remaining/timerTotal*100)+"%"
    );

    circle.classList.toggle("urgent",remaining<=5 && remaining>0);
}

setInterval(paintTimer,100);

function progressHTML(s) {

    const percent = Math.max(
        0,Math.min(100,(s.index+1)/s.total*100)
    );

    return `<div class="progress">
        <div style="width:${percent}%"></div>
    </div>`;
}

function answersHTML(s,interactive=false,reveal=false) {

    return `<div class="answer-grid">
        ${s.question.answers.map((a,i)=>{

            const tag = interactive ? "button" : "div";

            const status = reveal
                ? (i===s.correctIndex ? "correct" : "dim")
                : "";

            return `<${tag}
                class="answer-tile color-${i} ${status}"
                ${interactive ? `data-choice="${i}"` : ""}>
                <span class="symbol">${SYMBOLS[i]}</span>
                <span>
                    ${esc(a)}
                    ${reveal && i===s.correctIndex ? " ✓" : ""}
                </span>
            </${tag}>`;

        }).join("")}
    </div>`;
}

function rankHTML(entries,myId=null,limit=100) {

    return `<div class="ranking">
        ${(entries || []).slice(0,limit).map(p=>`
            <div class="rank-row
                ${p.rank===1?"first":""}
                ${p.id===myId?"me":""}">
                <span>
                    ${p.rank===1?"🥇":
                      p.rank===2?"🥈":
                      p.rank===3?"🥉":"#"+p.rank}
                </span>
                <span class="rank-name">
                    ${esc(p.nickname)}
                    ${p.id===myId?" (You)":""}
                </span>
                <span class="rank-score">${number(p.score)}</span>
            </div>
        `).join("")}
    </div>`;
}

function podiumHTML(entries) {

    if (!entries || !entries.length) return "";

    return `<div class="podium">
        ${[1,0,2].map(i=>{

            const p = entries[i];

            if (!p) return "";

            const color = p.rank===1?"gold":
                p.rank===2?"silver":"bronze";

            return `<div class="podium-place">
                <div style="font-size:42px">
                    ${p.rank===1?"🥇":p.rank===2?"🥈":"🥉"}
                </div>
                <div class="podium-name">${esc(p.nickname)}</div>
                <div class="podium-block ${color}">
                    <strong style="font-size:30px">#${p.rank}</strong>
                    <strong>${number(p.score)} pts</strong>
                </div>
            </div>`;

        }).join("")}
    </div>`;
}

function joinURL(pin) {

    const url = new URL("/join",location.origin);

    url.searchParams.set("pin",pin);

    // The PIN is a public invitation code, not a capability.
    return url.href;
}


// ==========================================================
// SELF-CONTAINED LOBBY QR ENCODER
// ==========================================================

const QuizRushQR = (() => {

    "use strict";

    /*
     * Each entry contains:
     *
     * Version
     * Error-correction codewords per block
     * Block groups: [number of blocks, data codewords per block]
     * Alignment pattern center coordinates
     *
     * All entries use QR error correction level L.
     */

    const VERSIONS = [
        null,

        {
            ecc: 7,
            groups: [[1, 19]],
            alignment: []
        },

        {
            ecc: 10,
            groups: [[1, 34]],
            alignment: [6, 18]
        },

        {
            ecc: 15,
            groups: [[1, 55]],
            alignment: [6, 22]
        },

        {
            ecc: 20,
            groups: [[1, 80]],
            alignment: [6, 26]
        },

        {
            ecc: 26,
            groups: [[1, 108]],
            alignment: [6, 30]
        },

        {
            ecc: 18,
            groups: [[2, 68]],
            alignment: [6, 34]
        },

        {
            ecc: 20,
            groups: [[2, 78]],
            alignment: [6, 22, 38]
        },

        {
            ecc: 24,
            groups: [[2, 97]],
            alignment: [6, 24, 42]
        },

        {
            ecc: 30,
            groups: [[2, 116]],
            alignment: [6, 26, 46]
        },

        {
            ecc: 18,
            groups: [[2, 68], [2, 69]],
            alignment: [6, 28, 50]
        }
    ];

    // ------------------------------------------------------
    // Galois field arithmetic
    // ------------------------------------------------------

    const EXP = new Uint8Array(512);
    const LOG = new Uint8Array(256);

    let gfValue = 1;

    for (let i = 0; i < 255; i++) {

        EXP[i] = gfValue;
        LOG[gfValue] = i;

        gfValue <<= 1;

        if (gfValue & 0x100) {
            gfValue ^= 0x11D;
        }
    }

    for (let i = 255; i < 512; i++) {
        EXP[i] = EXP[i - 255];
    }

    function multiply(a, b) {

        if (a === 0 || b === 0) {
            return 0;
        }

        return EXP[LOG[a] + LOG[b]];
    }

    // ------------------------------------------------------
    // Reed-Solomon generator polynomial
    // ------------------------------------------------------

    function generatorPolynomial(degree) {

        let polynomial = [1];

        for (let i = 0; i < degree; i++) {

            const next = new Array(
                polynomial.length + 1
            ).fill(0);

            for (let j = 0; j < polynomial.length; j++) {

                next[j] ^= polynomial[j];

                next[j + 1] ^= multiply(
                    polynomial[j],
                    EXP[i]
                );
            }

            polynomial = next;
        }

        return polynomial;
    }

    function reedSolomon(data, degree) {

        const generator = generatorPolynomial(degree);

        const message = [
            ...data,
            ...new Array(degree).fill(0)
        ];

        for (let i = 0; i < data.length; i++) {

            const factor = message[i];

            if (factor === 0) {
                continue;
            }

            for (let j = 0; j < generator.length; j++) {

                message[i + j] ^= multiply(
                    generator[j],
                    factor
                );
            }
        }

        return message.slice(data.length);
    }

    // ------------------------------------------------------
    // Bitstream and data encoding
    // ------------------------------------------------------

    function appendBits(target, value, length) {

        for (let i = length - 1; i >= 0; i--) {
            target.push((value >>> i) & 1);
        }
    }

    function dataCapacity(specification) {

        return specification.groups.reduce(
            (sum, group) => sum + group[0] * group[1],
            0
        );
    }

    function chooseVersion(byteLength) {

        for (let version = 1; version <= 10; version++) {

            const specification = VERSIONS[version];

            const countBits = version <= 9 ? 8 : 16;

            const requiredBits =
                4 + countBits + byteLength * 8;

            if (
                byteLength < Math.pow(2, countBits) &&
                requiredBits <= dataCapacity(specification) * 8
            ) {
                return version;
            }
        }

        throw new Error(
            "Join URL is too long for the built-in QR encoder."
        );
    }

    function encodeData(bytes, version) {

        const specification = VERSIONS[version];

        const capacity = dataCapacity(specification);

        const capacityBits = capacity * 8;

        const bits = [];

        // Byte-mode indicator: 0100.
        appendBits(bits, 0x4, 4);

        // Character count.
        appendBits(
            bits,
            bytes.length,
            version <= 9 ? 8 : 16
        );

        // UTF-8 bytes. Standard join URLs are ASCII.
        for (const byte of bytes) {
            appendBits(bits, byte, 8);
        }

        // Terminator.
        const terminator = Math.min(
            4,
            capacityBits - bits.length
        );

        appendBits(bits, 0, terminator);

        // Align to the next complete byte.
        while (bits.length % 8 !== 0) {
            bits.push(0);
        }

        const data = [];

        for (let i = 0; i < bits.length; i += 8) {

            let value = 0;

            for (let j = 0; j < 8; j++) {
                value = (value << 1) | bits[i + j];
            }

            data.push(value);
        }

        // Standard alternating QR pad codewords.
        let padIndex = 0;

        while (data.length < capacity) {

            data.push(
                padIndex % 2 === 0 ? 0xEC : 0x11
            );

            padIndex++;
        }

        if (data.length !== capacity) {
            throw new Error("QR data capacity mismatch.");
        }

        return data;
    }

    // ------------------------------------------------------
    // Split blocks, add ECC and interleave codewords
    // ------------------------------------------------------

    function makeCodewords(data, version) {

        const specification = VERSIONS[version];

        const blocks = [];
        let offset = 0;

        for (const [count, blockLength] of specification.groups) {

            for (let i = 0; i < count; i++) {

                const blockData = data.slice(
                    offset,
                    offset + blockLength
                );

                offset += blockLength;

                blocks.push({
                    data: blockData,
                    ecc: reedSolomon(
                        blockData,
                        specification.ecc
                    )
                });
            }
        }

        if (offset !== data.length) {
            throw new Error("QR block allocation mismatch.");
        }

        const result = [];

        const maxDataLength = Math.max(
            ...blocks.map(block => block.data.length)
        );

        // Interleave data codewords.
        for (let i = 0; i < maxDataLength; i++) {

            for (const block of blocks) {

                if (i < block.data.length) {
                    result.push(block.data[i]);
                }
            }
        }

        // Interleave error-correction codewords.
        for (let i = 0; i < specification.ecc; i++) {

            for (const block of blocks) {
                result.push(block.ecc[i]);
            }
        }

        return result;
    }

    // ------------------------------------------------------
    // QR matrix construction
    // ------------------------------------------------------

    function newMatrix(size) {

        return Array.from(
            {length: size},
            () => new Array(size).fill(false)
        );
    }

    function makeBaseMatrix(version) {

        const size = version * 4 + 17;

        const modules = newMatrix(size);
        const reserved = newMatrix(size);

        function setFunction(x, y, dark) {

            if (
                x < 0 || y < 0 ||
                x >= size || y >= size
            ) {
                return;
            }

            modules[y][x] = Boolean(dark);
            reserved[y][x] = true;
        }

        // Timing patterns.
        for (let i = 0; i < size; i++) {

            setFunction(6, i, i % 2 === 0);
            setFunction(i, 6, i % 2 === 0);
        }

        // Finder patterns with white separators.
        function finder(centerX, centerY) {

            for (let dy = -4; dy <= 4; dy++) {

                for (let dx = -4; dx <= 4; dx++) {

                    const distance = Math.max(
                        Math.abs(dx),
                        Math.abs(dy)
                    );

                    setFunction(
                        centerX + dx,
                        centerY + dy,
                        distance !== 2 && distance !== 4
                    );
                }
            }
        }

        finder(3, 3);
        finder(size - 4, 3);
        finder(3, size - 4);

        // Alignment patterns.
        function alignment(centerX, centerY) {

            for (let dy = -2; dy <= 2; dy++) {

                for (let dx = -2; dx <= 2; dx++) {

                    const distance = Math.max(
                        Math.abs(dx),
                        Math.abs(dy)
                    );

                    setFunction(
                        centerX + dx,
                        centerY + dy,
                        distance !== 1
                    );
                }
            }
        }

        const positions = VERSIONS[version].alignment;
        const last = positions.length - 1;

        for (let row = 0; row < positions.length; row++) {

            for (let col = 0; col < positions.length; col++) {

                // Skip only the three finder-pattern corners.
                if (
                    (row === 0 && col === 0) ||
                    (row === 0 && col === last) ||
                    (row === last && col === 0)
                ) {
                    continue;
                }

                alignment(
                    positions[col],
                    positions[row]
                );
            }
        }

        // Reserve format information positions.
        drawFormatBits(
            modules,
            reserved,
            size,
            0
        );

        // Version information is required from version 7.
        if (version >= 7) {

            let remainder = version;

            for (let i = 0; i < 12; i++) {

                remainder =
                    (remainder << 1) ^
                    (((remainder >>> 11) & 1) * 0x1F25);
            }

            const versionBits =
                (version << 12) | remainder;

            for (let i = 0; i < 18; i++) {

                const dark =
                    ((versionBits >>> i) & 1) !== 0;

                const a =
                    size - 11 + (i % 3);

                const b =
                    Math.floor(i / 3);

                setFunction(a, b, dark);
                setFunction(b, a, dark);
            }
        }

        return {
            size,
            modules,
            reserved
        };
    }

    // ------------------------------------------------------
    // Format information
    // ------------------------------------------------------

    function drawFormatBits(
        modules,
        reserved,
        size,
        mask
    ) {

        // Error correction L has format bits 01.
        const data = (1 << 3) | mask;

        let remainder = data;

        for (let i = 0; i < 10; i++) {

            remainder =
                (remainder << 1) ^
                (((remainder >>> 9) & 1) * 0x537);
        }

        const format =
            ((data << 10) | remainder) ^ 0x5412;

        function bit(index) {
            return ((format >>> index) & 1) !== 0;
        }

        function set(x, y, dark) {

            modules[y][x] = Boolean(dark);
            reserved[y][x] = true;
        }

        // First copy, around the upper-left finder.
        for (let i = 0; i <= 5; i++) {
            set(8, i, bit(i));
        }

        set(8, 7, bit(6));
        set(8, 8, bit(7));
        set(7, 8, bit(8));

        for (let i = 9; i < 15; i++) {
            set(14 - i, 8, bit(i));
        }

        // Second copy.
        for (let i = 0; i < 8; i++) {
            set(size - 1 - i, 8, bit(i));
        }

        for (let i = 8; i < 15; i++) {
            set(8, size - 15 + i, bit(i));
        }

        // Mandatory dark module.
        set(8, size - 8, true);
    }

    // ------------------------------------------------------
    // Place data in standard zigzag order
    // ------------------------------------------------------

    function placeCodewords(base, codewords) {

        const {size, modules, reserved} = base;

        let bitIndex = 0;
        const totalBits = codewords.length * 8;

        for (let right = size - 1; right >= 1; right -= 2) {

            // Skip the vertical timing column.
            if (right === 6) {
                right = 5;
            }

            const upward = ((right + 1) & 2) === 0;

            for (let vertical = 0; vertical < size; vertical++) {

                const y = upward
                    ? size - 1 - vertical
                    : vertical;

                for (let column = 0; column < 2; column++) {

                    const x = right - column;

                    if (reserved[y][x]) {
                        continue;
                    }

                    if (bitIndex < totalBits) {

                        const byte =
                            codewords[bitIndex >>> 3];

                        modules[y][x] = (
                            (
                                byte >>>
                                (7 - (bitIndex & 7))
                            ) & 1
                        ) !== 0;

                        bitIndex++;

                    } else {

                        // QR remainder bits are zero
                        // before masking.
                        modules[y][x] = false;
                    }
                }
            }
        }

        if (bitIndex !== totalBits) {
            throw new Error(
                "QR matrix cannot contain all codewords."
            );
        }
    }

    // ------------------------------------------------------
    // Standard QR mask patterns
    // ------------------------------------------------------

    function maskCondition(mask, x, y) {

        switch (mask) {

            case 0:
                return (x + y) % 2 === 0;

            case 1:
                return y % 2 === 0;

            case 2:
                return x % 3 === 0;

            case 3:
                return (x + y) % 3 === 0;

            case 4:
                return (
                    Math.floor(y / 2) +
                    Math.floor(x / 3)
                ) % 2 === 0;

            case 5:
                return (
                    (x * y) % 2 +
                    (x * y) % 3
                ) === 0;

            case 6:
                return (
                    (x * y) % 2 +
                    (x * y) % 3
                ) % 2 === 0;

            case 7:
                return (
                    (x + y) % 2 +
                    (x * y) % 3
                ) % 2 === 0;

            default:
                throw new Error("Invalid QR mask.");
        }
    }

    function applyMask(base, mask) {

        const {size, reserved} = base;

        const modules = base.modules.map(
            row => row.slice()
        );

        for (let y = 0; y < size; y++) {

            for (let x = 0; x < size; x++) {

                if (
                    !reserved[y][x] &&
                    maskCondition(mask, x, y)
                ) {
                    modules[y][x] = !modules[y][x];
                }
            }
        }

        drawFormatBits(
            modules,
            reserved,
            size,
            mask
        );

        return modules;
    }

    // ------------------------------------------------------
    // Mask quality scoring
    // ------------------------------------------------------

    function penaltyScore(modules) {

        const size = modules.length;
        let score = 0;

        // Rule 1: long runs of identical modules.
        function runPenalty(line) {

            let penalty = 0;
            let runLength = 1;

            for (let i = 1; i < line.length; i++) {

                if (line[i] === line[i - 1]) {

                    runLength++;

                } else {

                    if (runLength >= 5) {
                        penalty += 3 + runLength - 5;
                    }

                    runLength = 1;
                }
            }

            if (runLength >= 5) {
                penalty += 3 + runLength - 5;
            }

            return penalty;
        }

        // Rule 3: finder-like sequences.
        function finderPenalty(line) {

            const padded = [
                false, false, false, false,
                ...line,
                false, false, false, false
            ];

            let penalty = 0;

            for (let i = 0; i <= padded.length - 11; i++) {

                let pattern = 0;

                for (let j = 0; j < 11; j++) {

                    pattern =
                        (pattern << 1) |
                        Number(padded[i + j]);
                }

                // 00001011101 or 10111010000
                if (
                    pattern === 0x05D ||
                    pattern === 0x5D0
                ) {
                    penalty += 40;
                }
            }

            return penalty;
        }

        for (let i = 0; i < size; i++) {

            const row = modules[i];

            const column = modules.map(
                item => item[i]
            );

            score += runPenalty(row);
            score += runPenalty(column);

            score += finderPenalty(row);
            score += finderPenalty(column);
        }

        // Rule 2: monochrome 2x2 blocks.
        for (let y = 0; y < size - 1; y++) {

            for (let x = 0; x < size - 1; x++) {

                const value = modules[y][x];

                if (
                    value === modules[y][x + 1] &&
                    value === modules[y + 1][x] &&
                    value === modules[y + 1][x + 1]
                ) {
                    score += 3;
                }
            }
        }

        // Rule 4: dark/light balance.
        let dark = 0;

        for (const row of modules) {

            for (const value of row) {

                if (value) {
                    dark++;
                }
            }
        }

        const total = size * size;

        const balance = Math.floor(
            Math.abs(dark * 20 - total * 10) / total
        );

        score += balance * 10;

        return score;
    }

    // ------------------------------------------------------
    // Public encoder
    // ------------------------------------------------------

    function encode(text) {

        if (
            typeof text !== "string" ||
            text.length === 0
        ) {
            throw new Error("QR content cannot be empty.");
        }

        const bytes = new TextEncoder().encode(text);

        const version = chooseVersion(bytes.length);

        const data = encodeData(bytes, version);

        const codewords = makeCodewords(
            data,
            version
        );

        const base = makeBaseMatrix(version);

        placeCodewords(base, codewords);

        let bestMatrix = null;
        let bestPenalty = Infinity;
        let bestMask = 0;

        for (let mask = 0; mask < 8; mask++) {

            const candidate = applyMask(base, mask);

            const penalty = penaltyScore(candidate);

            if (penalty < bestPenalty) {

                bestPenalty = penalty;
                bestMatrix = candidate;
                bestMask = mask;
            }
        }

        return {
            version,
            mask: bestMask,
            size: bestMatrix.length,
            modules: bestMatrix
        };
    }

    // ------------------------------------------------------
    // High-contrast canvas renderer
    // ------------------------------------------------------

    function render(canvas, text) {

        if (!(canvas instanceof HTMLCanvasElement)) {
            throw new Error("QR canvas is unavailable.");
        }

        const qr = encode(text);

        const quietZone = 4;

        // Integer module size avoids blurry module edges.
        const scale = 10;

        const dimension =
            (qr.size + quietZone * 2) * scale;

        canvas.width = dimension;
        canvas.height = dimension;

        const context = canvas.getContext(
            "2d",
            {alpha: false}
        );

        if (!context) {
            throw new Error("Canvas rendering is unavailable.");
        }

        context.imageSmoothingEnabled = false;

        // White background includes the required quiet zone.
        context.fillStyle = "#ffffff";

        context.fillRect(
            0,
            0,
            dimension,
            dimension
        );

        // Pure black QR modules.
        context.fillStyle = "#000000";

        for (let y = 0; y < qr.size; y++) {

            for (let x = 0; x < qr.size; x++) {

                if (qr.modules[y][x]) {

                    context.fillRect(
                        (x + quietZone) * scale,
                        (y + quietZone) * scale,
                        scale,
                        scale
                    );
                }
            }
        }

        return qr;
    }

    return Object.freeze({
        encode,
        render
    });

})();


// ==========================================================
// LOBBY QR DISPLAY
// ==========================================================

function renderLobbyQR(url) {

    const canvas = $("lobbyQR");
    const fallback = $("lobbyQRError");

    if (!canvas || !fallback) {
        return;
    }

    try {

        QuizRushQR.render(canvas, url);

        canvas.hidden = false;

        fallback.hidden = true;
        fallback.textContent = "";

    } catch (error) {

        canvas.hidden = true;

        fallback.hidden = false;

        fallback.textContent =
            "QR code unavailable. Use the join link " +
            "or enter the game PIN manually.";
    }
}


// ==========================================================
// HOST GAME CONTROLLER
// ==========================================================

let hostBusy = false;
let hostRenderKey = "";

function hostAPI(path,body={}) {
    return api(path,body,hostCapability);
}

async function createLobby(quiz) {

    if (hostBusy) return;

    if (hostCapability) {

        if (!confirm(
            "Create another game? Your saved host session will be replaced. " +
            "End any previous game first if you still need to control it."
        )) return;
    }

    hostBusy = true;

    try {

        const result = await api(
            "/api/create",
            {quiz:validateQuiz(quiz)},
            null,
            90000
        );

        hostCapability = result.hostCapability;

        if (!writeStorage(HOST_KEY,hostCapability)) {
            toast(
                "Host session cannot be saved. Do not refresh this page."
            );
        }

        hostState = result.state;

        showScreen("hostGame");
        hostRenderKey = "";
        renderHost(hostState);

        pollHost(generation);

    } catch(error) {
        toast(error.message);

    } finally {
        hostBusy = false;
    }
}

async function resumeHost() {

    if (!hostCapability || hostBusy) return;

    hostBusy = true;

    try {

        const result = await hostAPI("/api/host/state");

        hostState = result.state;

        showScreen("hostGame");

        hostRenderKey = "";
        renderHost(hostState);

        pollHost(generation);

    } catch(error) {

        if ([401,403,404].includes(error.status)) {
            hostCapability = "";
            removeStorage(HOST_KEY);
            renderLibrary();
        }

        toast(error.message);

    } finally {
        hostBusy = false;
    }
}

function acceptHostState(s) {

    if (hostState &&
        s.gameId===hostState.gameId &&
        s.revision<hostState.revision) return;

    hostState = s;

    if (screen==="hostGame") renderHost(s);
}

async function hostAction(action,extra={}) {

    if (hostBusy || !hostState) return;

    hostBusy = true;

    const g = generation;

    try {

        const result = await hostAPI("/api/host/action",{
            gameId:hostState.gameId,
            questionId:hostState.questionId,
            action,
            ...extra
        });

        if (g!==generation) return;

        acceptHostState(result.state);

    } catch(error) {

        if (g===generation) toast(error.message);

    } finally {
        hostBusy = false;
    }
}

async function pollHost(g) {

    if (g!==generation || screen!=="hostGame") return;

    let delay = 850+Math.random()*250;

    try {

        const result = await hostAPI("/api/host/state");

        if (g!==generation) return;

        connection(true);
        acceptHostState(result.state);

    } catch(error) {

        if (g!==generation) return;

        if ([401,403,404].includes(error.status)) {

            hostCapability = "";
            hostState = null;
            removeStorage(HOST_KEY);

            openLibrary();
            toast(error.message);
            return;
        }

        connection(false,"Reconnecting to server...");
        delay = error.status===429 ? 5000 : 2500;

    } finally {

        if (g===generation && screen==="hostGame") {
            setTimeout(()=>pollHost(g),delay);
        }
    }
}

function renderHost(s) {

    const signature = (s.players || []).map(p=>
        p.id+":"+p.connected
    ).join(",");

    const key = [
        s.gameId,s.revision,s.phase,signature
    ].join("|");

    if (key===hostRenderKey) {

        if (s.phase==="question") {
            syncTimer(s.remaining,s.question.time);
        }

        return;
    }

    hostRenderKey = key;

    const header = `
        <div class="stage-top">
            <div>
                <div class="eyebrow">Host dashboard · PIN ${esc(s.pin)}</div>
                <h2>${esc(s.title)}</h2>
            </div>
            <div class="actions">
                <button class="btn white" id="gameLibrary">Library</button>
                ${!["ended","finished"].includes(s.phase)
                    ? `<button class="btn danger" id="endGame">
                        End game
                       </button>` : ""}
            </div>
        </div>`;

    const node = $("hostContent");

    if (s.phase==="lobby") {

        const url = joinURL(s.pin);

        node.innerHTML = header+`
            <section class="center">
                <div class="eyebrow">Join the game</div>
                <div class="pin-card">
                    <div class="muted">Open this link on your device</div>
                    <div class="join-url">
                        <a href="${esc(url)}" target="_blank" rel="noopener">
                            ${esc(url)}
                        </a>
                    </div>
                    <div class="muted">Game PIN</div>
                    <div class="pin">${esc(s.pin)}</div>

                    <div class="qr-join-card">
                        <h3 class="qr-join-heading">
                            Scan to join
                        </h3>

                        <canvas
                            id="lobbyQR"
                            class="qr-canvas"
                            width="290"
                            height="290"
                            role="img"
                            aria-label="QR code for joining this game">
                        </canvas>

                        <p class="qr-join-description">
                            Open your phone camera and scan.
                            Your game PIN will be filled automatically.
                            Enter a nickname to join.
                        </p>

                        <p
                            id="lobbyQRError"
                            class="qr-fallback"
                            role="status"
                            hidden>
                        </p>
                    </div>

                    <button class="btn secondary" id="copyInvite">
                        Copy invitation
                    </button>
                </div>
                <div class="notice">
                    Players can join from any internet-connected device.
                    Maximum 100 players in this room.
                </div>
                <h1 style="font-size:36px">
                    ${s.playerCount} player${s.playerCount===1?"":"s"} joined
                </h1>
                <div class="player-cloud">
                    ${s.players.map(p=>`
                        <div class="player-chip">
                            <span class="dot ${p.connected?"":"offline"}"></span>
                            ${esc(p.nickname)}
                            <button data-remove="${esc(p.id)}"
                                    aria-label="Remove player">×</button>
                        </div>
                    `).join("")}
                </div>
                ${s.playerCount===0
                    ? `<div class="loader"></div><p>Waiting for players...</p>`
                    : ""}
                <button class="btn success large" id="startGame"
                    ${s.playerCount===0?"disabled":""}>
                    Start game →
                </button>
                <p class="small" style="margin-top:20px">
                    New players cannot join after the game starts.
                </p>
            </section>`;

        renderLobbyQR(url);

        $("copyInvite").onclick = ()=>copyText(
            "Join QuizRush Live!\n"+url+"\nGame PIN: "+s.pin
        );

        $("startGame").onclick = ()=>hostAction("start");

        node.querySelectorAll("[data-remove]").forEach(button=>{

            button.onclick = ()=>{

                if (confirm("Remove this player?")) {
                    hostAction("remove",{
                        playerId:button.dataset.remove
                    });
                }
            };
        });

    } else if (["question","closed"].includes(s.phase)) {

        const closed = s.phase==="closed";

        node.innerHTML = header+`
            ${progressHTML(s)}
            <div class="eyebrow center">
                Question ${s.index+1} of ${s.total}
            </div>
            <div class="question-box">
                <h2>${esc(s.question.text)}</h2>
            </div>
            <div class="timer-row">
                ${timerHTML()}
                <div class="center">
                    <div class="counter">${s.answerCount}/${s.playerCount}</div>
                    <div>Answers received</div>
                </div>
                <strong>${closed?"Answering closed":"Answering open"}</strong>
            </div>
            ${answersHTML(s)}
            <div class="controls">
                ${closed
                    ? `<button class="btn white large" id="revealAnswer">
                        Reveal answer →
                       </button>`
                    : `<button class="btn white" id="closeAnswer">
                        Close answering early
                       </button>`}
            </div>
            <div class="notice center">
                ${closed
                    ? "All answers are locked. Reveal when ready."
                    : "The server controls the deadline and scoring."}
            </div>`;

        syncTimer(closed?0:s.remaining,s.question.time);

        if (closed) {
            $("revealAnswer").onclick = ()=>hostAction("reveal");
        } else {
            $("closeAnswer").onclick = ()=>{

                if (confirm("Close answering now?")) {
                    hostAction("close");
                }
            };
        }

    } else if (s.phase==="reveal") {

        const maximum = Math.max(1,...s.distribution);

        node.innerHTML = header+`
            <div class="center">
                <div class="eyebrow">Answer reveal</div>
                <h1>${esc(s.question.text)}</h1>
            </div>
            <div class="distribution">
                ${s.distribution.map((count,i)=>`
                    <div class="bar-column">
                        <strong style="font-size:23px">${count}</strong>
                        <div class="bar color-${i}"
                             style="height:${Math.max(3,count/maximum*70)}%">
                        </div>
                        <strong>
                            ${SYMBOLS[i]} ${i===s.correctIndex?"✓":""}
                        </strong>
                    </div>
                `).join("")}
            </div>
            ${answersHTML(s,false,true)}
            <div class="glass center" style="margin-top:25px">
                <h2>
                    ${s.distribution[s.correctIndex]} of ${s.playerCount}
                    answered correctly
                </h2>
                <p style="margin:0">
                    ${s.playerCount-s.answerCount} unanswered
                    · Speed-based points awarded
                </p>
            </div>
            <div class="controls">
                <button class="btn white large" id="showRanking">
                    Show leaderboard →
                </button>
            </div>`;

        $("showRanking").onclick = ()=>hostAction("leaderboard");

    } else if (s.phase==="leaderboard") {

        node.innerHTML = header+`
            <div class="center">
                <div class="eyebrow">After question ${s.index+1}</div>
                <h1 style="font-size:46px">Leaderboard</h1>
            </div>
            ${rankHTML(s.leaderboard)}
            <div class="controls">
                <button class="btn white large" id="nextGameQuestion">
                    ${s.index+1===s.total
                        ?"Final rankings →":"Next question →"}
                </button>
            </div>`;

        $("nextGameQuestion").onclick = ()=>hostAction("next");

    } else if (s.phase==="finished") {

        node.innerHTML = header+`
            <div class="center">
                <div class="big-icon">🏆</div>
                <div class="eyebrow">Game complete</div>
                <h1 style="font-size:clamp(36px,7vw,60px)">
                    Final rankings
                </h1>
                <p>${esc(s.title)}</p>
            </div>
            ${podiumHTML(s.leaderboard)}
            ${rankHTML(s.leaderboard)}
            <div class="controls">
                <button class="btn white large" id="finishGame">
                    Back to quiz library
                </button>
            </div>`;

        $("finishGame").onclick = openLibrary;

    } else {

        node.innerHTML = header+`
            <div class="wait-screen">
                <div class="big-icon">👋</div>
                <h1>Game ended</h1>
                <button class="btn white" id="finishGame">
                    Back to library
                </button>
            </div>`;

        $("finishGame").onclick = openLibrary;
    }

    $("gameLibrary").onclick = openLibrary;

    if ($("endGame")) {

        $("endGame").onclick = ()=>{

            if (confirm("End this game for all players?")) {
                hostAction("end");
            }
        };
    }
}

// ==========================================================
// PLAYER JOIN AND RECONNECTION
// ==========================================================

const params = new URLSearchParams(location.search);
const initialPin = params.get("pin") || "";

$("pinInput").value = /^\d{6}$/.test(initialPin) ? initialPin : "";

$("pinInput").oninput = ()=>{

    $("pinInput").value = $("pinInput").value
        .replace(/\D/g,"")
        .slice(0,6);
};

let joining = false;
let submitting = false;
let playerRenderKey = "";

function openJoin(message="") {

    if (!confirmDiscard()) return;

    showScreen("join");
    setError("joinError",message);
    connection(true,"Ready to join");
}

function forgetPlayer(message="") {

    playerSession = null;
    playerState = null;
    submitting = false;
    playerRenderKey = "";

    removeStorage(PLAYER_KEY);

    openJoin(message);
}

function playerAPI(path,extra={}) {

    if (!playerSession) {
        return Promise.reject(new Error("Player session missing."));
    }

    return api(path,{
        pin:playerSession.pin,
        gameId:playerSession.gameId,
        capability:playerSession.capability,
        ...extra
    });
}

$("joinForm").onsubmit = async event=>{

    event.preventDefault();

    if (joining) return;

    const pin = $("pinInput").value.trim();
    const nickname = $("nicknameInput").value.trim();

    if (!/^\d{6}$/.test(pin) || !nickname) {
        setError("joinError","Enter your PIN and nickname.");
        return;
    }

    joining = true;

    $("joinButton").disabled = true;
    $("joinButton").textContent = "Joining...";
    setError("joinError","");

    const g = generation;

    try {

        const result = await api(
            "/api/join",
            {pin,nickname},
            null,
            90000
        );

        if (g!==generation) return;

        playerSession = result.session;
        playerState = null;
        submitting = false;

        if (!writeStorage(PLAYER_KEY,playerSession)) {
            toast("Session storage unavailable. Do not refresh.");
        }

        showScreen("playerGame");
        playerRenderKey = "";

        $("playerContent").innerHTML = `
            <div class="wait-screen">
                <div class="loader"></div>
                <h1>Joining game...</h1>
            </div>`;

        pollPlayer(generation);

    } catch(error) {

        if (g===generation) setError("joinError",error.message);

    } finally {

        joining = false;
        $("joinButton").disabled = false;
        $("joinButton").textContent = "Enter game →";
    }
};

function resumePlayer() {

    if (!playerSession ||
        typeof playerSession !== "object" ||
        typeof playerSession.capability !== "string" ||
        typeof playerSession.gameId !== "string" ||
        !/^\d{6}$/.test(playerSession.pin || "")) {
        openJoin();
        return;
    }

    $("pinInput").value = playerSession.pin;
    $("nicknameInput").value = playerSession.nickname || "";

    showScreen("playerGame");
    playerRenderKey = "";

    $("playerContent").innerHTML = `
        <div class="wait-screen">
            <div class="loader"></div>
            <h1>Reconnecting...</h1>
            <p>Restoring your saved player session.</p>
            <button class="btn white" id="cancelReconnect">
                Join another game
            </button>
        </div>`;

    $("cancelReconnect").onclick = ()=>forgetPlayer();

    pollPlayer(generation);
}

async function pollPlayer(g) {

    if (g!==generation || screen!=="playerGame") return;

    let delay = 850+Math.random()*300;

    try {

        const result = await playerAPI("/api/player/state");

        if (g!==generation) return;

        const incoming = result.state;

        if (playerState &&
            incoming.gameId===playerState.gameId &&
            incoming.revision<playerState.revision) return;

        playerState = incoming;

        connection(true);
        renderPlayer(incoming);

    } catch(error) {

        if (g!==generation) return;

        if ([401,403,404].includes(error.status)) {
            forgetPlayer(error.message);
            return;
        }

        connection(false,"Reconnecting...");
        delay = error.status===429 ? 5000 : 2500;

    } finally {

        if (g===generation && screen==="playerGame") {
            setTimeout(()=>pollPlayer(g),delay);
        }
    }
}

// ==========================================================
// PLAYER GAME SCREENS
// ==========================================================

function renderPlayer(s) {

    const me = s.me;

    const key = [
        s.gameId,s.phase,s.questionId,
        me.answered,me.selected,me.score,
        me.rank,s.playerCount
    ].join("|");

    if (key===playerRenderKey) {

        if (s.phase==="question") {
            syncTimer(s.remaining,s.question.time);
        }

        return;
    }

    playerRenderKey = key;

    const node = $("playerContent");

    const header = `
        <div class="player-top">
            <div>
                <div class="eyebrow">QuizRush Live</div>
                <strong>${esc(me.nickname)}</strong>
            </div>
            <div class="score-pill">
                <small>Score</small>
                <strong>${number(me.score)}</strong>
            </div>
        </div>`;

    if (s.phase==="lobby") {

        node.innerHTML = header+`
            <div class="wait-screen">
                <div class="big-icon">🎉</div>
                <h1>You're in!</h1>
                <p>Welcome, <strong>${esc(me.nickname)}</strong>.</p>
                <div class="glass">
                    <h2>${esc(s.title)}</h2>
                    <p style="margin:0">${s.playerCount} players joined</p>
                </div>
                <div class="loader"></div>
                <p>Waiting for the host to start...</p>
                <button class="btn white" id="leaveLobby">Leave lobby</button>
            </div>`;

        $("leaveLobby").onclick = leaveLobby;

    } else if (s.phase==="question" && !me.answered) {

        node.innerHTML = header+`
            ${progressHTML(s)}
            <div class="eyebrow center">
                Question ${s.index+1} of ${s.total}
            </div>
            <div class="question-box">
                <h2>${esc(s.question.text)}</h2>
            </div>
            <div class="timer-row" style="justify-content:center">
                ${timerHTML()}
                <div>
                    <strong>Time remaining</strong>
                    <div class="small">
                        Faster correct answers earn more points.
                    </div>
                </div>
            </div>
            ${answersHTML(s,true)}
            <div class="error" id="answerError" hidden></div>
            <p class="center small" style="margin-top:20px">
                Choose one answer. Your selection is final.
            </p>`;

        syncTimer(s.remaining,s.question.time);

        node.querySelectorAll("[data-choice]").forEach(button=>{

            button.disabled = submitting;

            button.onclick = ()=>sendAnswer(
                Number(button.dataset.choice)
            );
        });

    } else if (["question","closed"].includes(s.phase)) {

        node.innerHTML = header+`
            <div class="wait-screen">
                <div class="big-icon">${me.answered?"🔒":"⏰"}</div>
                <h1>${me.answered?"Answer locked!":"Time's up!"}</h1>
                ${me.answered
                    ? `<div class="glass">
                        <div class="small">Your answer</div>
                        <h2 style="margin:10px 0 0">
                            ${SYMBOLS[me.selected]}
                            ${esc(s.question.answers[me.selected])}
                        </h2>
                       </div>`
                    : `<p>You did not submit an answer in time.</p>`}
                <div class="loader"></div>
                <p>Waiting for the host to reveal the answer...</p>
            </div>`;

    } else if (s.phase==="reveal") {

        const result = s.result || {
            correct:false,selected:null,points:0
        };

        node.innerHTML = header+`
            <div class="feedback ${result.correct?"good":"bad"}">
                <div class="big-icon">
                    ${result.correct?"✓":result.selected===null?"⏰":"✕"}
                </div>
                <h1>
                    ${result.correct?"Correct!":
                      result.selected===null?"No answer":"Not quite!"}
                </h1>
                <div class="points">+${number(result.points)}</div>
                <p>Points earned</p>
                ${result.correct && me.streak>1
                    ? `<p>🔥 ${me.streak} correct answers in a row!</p>`
                    : ""}
            </div>
            <div class="glass center">
                <div class="small">Correct answer</div>
                <h2 style="margin:10px 0">
                    ${SYMBOLS[s.correctIndex]}
                    ${esc(s.question.answers[s.correctIndex])}
                </h2>
            </div>
            <p class="center" style="margin-top:25px">
                Waiting for the leaderboard...
            </p>`;

    } else if (s.phase==="leaderboard") {

        node.innerHTML = header+`
            <div class="center">
                <div class="eyebrow">Leaderboard</div>
                <h1 style="font-size:54px;margin:12px 0">#${me.rank}</h1>
                <p>Your current rank</p>
            </div>
            ${rankHTML(s.leaderboard,me.id,10)}
            ${me.rank>10
                ? `<div class="glass center">
                    You: #${me.rank} · ${number(me.score)} points
                   </div>` : ""}
            <p class="center" style="margin-top:25px">
                Get ready for the next question...
            </p>`;

    } else if (s.phase==="finished") {

        node.innerHTML = header+`
            <div class="wait-screen" style="padding-top:10px">
                <div class="big-icon">${me.rank===1?"🏆":"👏"}</div>
                <h1>${me.rank===1?"You're a champion!":"Well played!"}</h1>
                <div class="glass">
                    <div class="eyebrow">Your final rank</div>
                    <div class="points">#${me.rank}</div>
                    <h2>${number(me.score)} points</h2>
                    <p style="margin:0">
                        ${me.correctCount} of ${s.total} correct answers
                    </p>
                </div>
            </div>
            ${podiumHTML(s.leaderboard)}
            ${rankHTML(s.leaderboard,me.id)}
            <div class="controls">
                <button class="btn white large" id="joinAnother">
                    Join another game
                </button>
            </div>`;

        $("joinAnother").onclick = ()=>forgetPlayer();

    } else {

        node.innerHTML = header+`
            <div class="wait-screen">
                <div class="big-icon">👋</div>
                <h1>Game ended</h1>
                <p>The host has ended this session.</p>
                <button class="btn white large" id="joinAnother">
                    Join another game
                </button>
            </div>`;

        $("joinAnother").onclick = ()=>forgetPlayer();
    }
}

async function sendAnswer(choice) {

    if (submitting ||
        !playerState ||
        playerState.phase!=="question" ||
        playerState.me.answered) return;

    submitting = true;

    const g = generation;
    const questionId = playerState.questionId;

    document.querySelectorAll("[data-choice]").forEach(button=>{

        button.disabled = true;

        if (Number(button.dataset.choice)===choice) {
            button.classList.add("selected");
        }
    });

    try {

        const result = await playerAPI("/api/player/answer",{
            questionId,choice
        });

        if (g!==generation) return;

        if (playerState &&
            playerState.questionId===questionId &&
            ["question","closed"].includes(playerState.phase)) {

            playerState.me.answered = true;
            playerState.me.selected = result.selected;

            playerRenderKey = "";
            renderPlayer(playerState);
        }

    } catch(error) {

        if (g!==generation) return;

        if ([401,403,404].includes(error.status)) {
            forgetPlayer(error.message);
            return;
        }

        if ($("answerError")) {
            setError("answerError",error.message);
        }

        toast(error.message);

    } finally {

        if (g===generation) {

            submitting = false;

            if (playerState &&
                playerState.phase==="question" &&
                !playerState.me.answered) {

                document.querySelectorAll("[data-choice]")
                    .forEach(button=>{
                        button.disabled = false;
                        button.classList.remove("selected");
                    });
            }
        }
    }
}

async function leaveLobby() {

    if (!confirm("Leave this lobby?")) return;

    try {

        await playerAPI("/api/player/leave");
        forgetPlayer();

    } catch(error) {
        toast(error.message);
    }
}

// ==========================================================
// NAVIGATION AND STARTUP
// ==========================================================

$("brand").onclick = openLibrary;
$("navHost").onclick = openLibrary;

$("navJoin").onclick = ()=>{

    if (!confirmDiscard()) return;

    if (playerSession) {
        resumePlayer();
    } else {
        openJoin();
    }
};

initializeLibrary();

if (location.pathname==="/join") {

    if (playerSession &&
        (!initialPin || playerSession.pin===initialPin)) {
        resumePlayer();
    } else {
        openJoin();
    }

} else {

    showScreen("library");
    renderLibrary();

    connection(true,"Quiz Studio");
}
</script>
</body>
</html>
"""


# ============================================================
# BOUNDED THREADED HTTP SERVER
# ============================================================

class BoundedHTTPServer(ThreadingMixIn, HTTPServer):

    daemon_threads = True
    allow_reuse_address = True
    request_queue_size = 128

    def __init__(self, address, handler):

        self.slots = threading.BoundedSemaphore(MAX_THREADS)

        super().__init__(address, handler)

    def process_request(self, request, client_address):

        if not self.slots.acquire(blocking=False):

            try:

                request.settimeout(0.25)

                body = (
                    b'{"ok":false,"error":'
                    b'"Server busy. Please retry shortly."}'
                )

                response = (
                    b"HTTP/1.1 503 Service Unavailable\r\n"
                    b"Content-Type: application/json\r\n"
                    b"Connection: close\r\n"
                    b"Cache-Control: no-store\r\n"
                    b"Retry-After: 2\r\n"
                    + b"Content-Length: "
                    + str(len(body)).encode("ascii")
                    + b"\r\n\r\n"
                    + body
                )

                request.sendall(response)

            except OSError:
                pass

            finally:
                self.shutdown_request(request)

            return

        try:
            super().process_request(request, client_address)

        except BaseException:

            self.slots.release()
            self.shutdown_request(request)
            raise

    def process_request_thread(self, request, client_address):

        try:
            super().process_request_thread(
                request, client_address
            )

        finally:
            self.slots.release()

    def handle_error(self, request, client_address):

        # Avoid logging untrusted request paths or capabilities.
        print(
            "HTTP connection handling error.",
            file=sys.stderr,
            flush=True
        )


# ============================================================
# HTTP REQUEST HANDLER
# ============================================================

class Handler(BaseHTTPRequestHandler):

    protocol_version = "HTTP/1.1"
    server_version = "QuizRush"
    sys_version = ""

    def setup(self):

        super().setup()

        self.connection.settimeout(SOCKET_TIMEOUT)

    def log_message(self, fmt, *args):

        # Do not log request paths, headers or bodies.
        pass

    def peer(self):

        # Do not trust arbitrary client-supplied X-Forwarded-For.
        return self.client_address[0]

    def security_headers(self, nonce=None):

        self.send_header(
            "Cache-Control",
            "no-store, no-cache, must-revalidate"
        )

        self.send_header(
            "X-Content-Type-Options",
            "nosniff"
        )

        self.send_header(
            "X-Frame-Options",
            "DENY"
        )

        self.send_header(
            "Referrer-Policy",
            "no-referrer"
        )

        self.send_header(
            "Permissions-Policy",
            "camera=(), microphone=(), geolocation=()"
        )

        script_policy = (
            f"'nonce-{nonce}'"
            if nonce else "'none'"
        )

        self.send_header(
            "Content-Security-Policy",
            "default-src 'none'; "
            f"script-src {script_policy}; "
            "style-src 'unsafe-inline'; "
            "img-src 'self' data:; "
            "connect-src 'self'; "
            "font-src 'none'; "
            "object-src 'none'; "
            "base-uri 'none'; "
            "frame-ancestors 'none'; "
            "form-action 'self'"
        )

        if PUBLIC_HOST:

            self.send_header(
                "Strict-Transport-Security",
                "max-age=31536000"
            )

    def send_bytes(
        self,
        body,
        content_type,
        status=200,
        nonce=None
    ):

        try:

            self.send_response(status)

            self.send_header(
                "Content-Type",
                content_type
            )

            self.send_header(
                "Content-Length",
                str(len(body))
            )

            self.send_header(
                "Connection",
                "close"
            )

            self.security_headers(nonce)

            if status == 429:
                self.send_header("Retry-After", "5")

            if status == 503:
                self.send_header("Retry-After", "2")

            self.end_headers()

            if self.command != "HEAD":
                self.wfile.write(body)

        except (OSError, TimeoutError):
            pass

        finally:
            self.close_connection = True

    def send_json(self, data, status=200):

        body = json.dumps(
            data,
            ensure_ascii=False,
            separators=(",", ":"),
            allow_nan=False
        ).encode("utf-8")

        self.send_bytes(
            body,
            "application/json; charset=utf-8",
            status
        )

    def success(self, data=None):

        self.send_json({
            "ok": True,
            **(data or {})
        })

    def failure(self, error):

        if isinstance(error, APIError):

            self.send_json({
                "ok": False,
                "error": error.message
            }, error.status)

        else:

            # Log the error class only, not user data.
            print(
                "Application error:",
                type(error).__name__,
                file=sys.stderr,
                flush=True
            )

            self.send_json({
                "ok": False,
                "error": "Unexpected server error. Please retry."
            }, 500)

    def send_error(self, code, message=None, explain=None):

        self.send_json({
            "ok": False,
            "error": "Invalid HTTP request."
        }, code)

    def check_origin(self):
        """
        API calls require:
        - POST
        - JSON content type
        - custom request header
        - exact same-origin Origin header
        - compatible Fetch Metadata when present

        No CORS permissions are granted.

        Origin checks protect browser cross-site requests,
        not against arbitrary non-browser HTTP clients.
        """

        if self.headers.get("X-QuizRush-Request") != "1":
            fail("Invalid request header.", 403)

        fetch_site = self.headers.get("Sec-Fetch-Site")

        if fetch_site and fetch_site != "same-origin":
            fail("Cross-origin requests are not allowed.", 403)

        origin = self.headers.get("Origin", "")

        if len(origin) > 300:
            fail("Invalid request origin.", 403)

        if PUBLIC_HOST:

            expected = "https://" + PUBLIC_HOST

            if origin != expected:
                fail("Cross-origin request blocked.", 403)

        else:

            # Local development is restricted to loopback origins.
            allowed = {
                f"http://localhost:{PORT}",
                f"http://127.0.0.1:{PORT}",
                f"http://[::1]:{PORT}"
            }

            if origin not in allowed:
                fail(
                    "Invalid origin. Open the app using its "
                    "configured Render hostname or localhost.",
                    403
                )

    def read_json(self):

        if self.headers.get("Transfer-Encoding"):
            fail("Transfer encoding is not supported.")

        content_type = self.headers.get(
            "Content-Type", ""
        ).split(";")[0].strip().lower()

        if content_type != "application/json":
            fail("Expected application/json.", 415)

        lengths = self.headers.get_all("Content-Length") or []

        if len(lengths) != 1:
            fail("Invalid request length.")

        try:
            length = int(lengths[0])

        except ValueError:
            fail("Invalid request length.")

        if length <= 0:
            fail("Missing request body.")

        if length > MAX_BODY:
            fail("Request body is too large.", 413)

        try:

            raw = self.rfile.read(length)

            if len(raw) != length:
                fail("Incomplete request body.")

            def reject_constant(value):
                raise ValueError("Non-finite JSON number.")

            data = json.loads(
                raw.decode("utf-8"),
                parse_constant=reject_constant
            )

        except (
            UnicodeDecodeError,
            ValueError,
            RecursionError
        ):
            fail("Invalid JSON request.")

        except (OSError, TimeoutError):
            fail("Request timed out.", 408)

        if not isinstance(data, dict):
            fail("Expected a JSON object.")

        return data

    def serve_page(self):

        nonce = secrets.token_urlsafe(24)

        body = HTML.replace(
            "__NONCE__", nonce
        ).encode("utf-8")

        self.send_bytes(
            body,
            "text/html; charset=utf-8",
            nonce=nonce
        )

    def do_HEAD(self):

        self.do_GET()

    def do_GET(self):

        try:

            path = urlsplit(self.path).path

            with LOCK:

                rate_limit(
                    ("get-peer", self.peer()),
                    240,
                    60
                )

            if path in ("/", "/join", "/host"):

                self.serve_page()
                return

            if path == "/health":

                self.success({
                    "service": "QuizRush Live Cloud"
                })

                return

            if path == "/favicon.ico":

                self.send_bytes(
                    b"",
                    "image/x-icon",
                    204
                )

                return

            fail("Page not found.", 404)

        except Exception as error:

            self.failure(error)

    def do_OPTIONS(self):

        self.send_json({
            "ok": False,
            "error": "Cross-origin requests are not supported."
        }, 405)

    def do_POST(self):

        try:

            path = urlsplit(self.path).path

            allowed_paths = {
                "/api/create",
                "/api/join",
                "/api/host/state",
                "/api/host/action",
                "/api/player/state",
                "/api/player/answer",
                "/api/player/leave"
            }

            if path not in allowed_paths:
                fail("Endpoint not found.", 404)

            self.check_origin()

            peer = self.peer()

            with LOCK:

                # Broad limits allow many polling clients
                # behind a common reverse proxy.
                rate_limit(
                    ("api-peer", peer),
                    12000,
                    60
                )

                rate_limit(
                    ("api-global",),
                    24000,
                    60
                )

            payload = self.read_json()

            # All game mutations and snapshots are protected
            # by one lock. Network writes occur outside it.
            with LOCK:

                expire_rooms()

                if path == "/api/create":

                    result = create_room(payload, peer)

                elif path == "/api/join":

                    result = join_room(payload, peer)

                elif path.startswith("/api/host/"):

                    capability = self.headers.get(
                        "X-Host-Capability", ""
                    )

                    room = authenticate_host(capability)

                    if path == "/api/host/state":

                        result = {
                            "state": host_view(room)
                        }

                    else:

                        result = {
                            "state": host_action(room, payload)
                        }

                else:

                    room, player = authenticate_player(payload)

                    if path == "/api/player/state":

                        result = {
                            "state": player_view(room, player)
                        }

                    elif path == "/api/player/answer":

                        result = submit_answer(
                            room,
                            player,
                            payload
                        )

                    elif path == "/api/player/leave":

                        if room["phase"] != "lobby":
                            fail(
                                "Game has started. Close your browser "
                                "and reconnect later if needed.",
                                409
                            )

                        room["players"].pop(player["id"], None)

                        room["playerIndex"].pop(
                            player["capHash"],
                            None
                        )

                        room["revision"] += 1

                        result = {}

                    else:
                        fail("Endpoint not found.", 404)

            self.success(result)

        except Exception as error:

            self.failure(error)


# ============================================================
# BACKGROUND CLOCK AND CLEANUP
# ============================================================

def maintenance():

    cleanup_at = monotonic()

    while not STOP_EVENT.wait(0.1):

        with LOCK:

            for room in ROOMS.values():
                tick(room)

            current = monotonic()

            if current >= cleanup_at:

                expire_rooms()

                stale = [
                    key
                    for key, value in RATE_LIMITS.items()
                    if current - value[1] > 600
                ]

                for key in stale:
                    RATE_LIMITS.pop(key, None)

                cleanup_at = current + 15


# ============================================================
# APPLICATION STARTUP
# ============================================================

def main():

    global SERVER

    if not 1 <= PORT <= 65535:

        print(
            "PORT must be between 1 and 65535.",
            file=sys.stderr
        )

        return 1

    if PUBLIC_HOST and not re.fullmatch(
        r"[a-z0-9.-]{1,253}",
        PUBLIC_HOST
    ):

        print(
            "Invalid RENDER_EXTERNAL_HOSTNAME.",
            file=sys.stderr
        )

        return 1

    try:

        SERVER = BoundedHTTPServer(
            ("0.0.0.0", PORT),
            Handler
        )

    except OSError as error:

        print(
            "Unable to start HTTP server:",
            error,
            file=sys.stderr
        )

        return 1

    worker = threading.Thread(
        target=maintenance,
        daemon=True,
        name="QuizRushMaintenance"
    )

    worker.start()

    def shutdown_handler(signum, frame):

        STOP_EVENT.set()

        threading.Thread(
            target=SERVER.shutdown,
            daemon=True
        ).start()

    signal.signal(signal.SIGTERM, shutdown_handler)
    signal.signal(signal.SIGINT, shutdown_handler)

    print("=" * 60, flush=True)
    print("QuizRush Live Cloud", flush=True)
    print(f"Listening on 0.0.0.0:{PORT}", flush=True)

    if PUBLIC_HOST:

        print(
            "Public URL: https://" + PUBLIC_HOST,
            flush=True
        )

    else:

        print(
            f"Local URL: http://localhost:{PORT}",
            flush=True
        )

    print(f"Maximum rooms: {MAX_ROOMS}", flush=True)
    print(f"Maximum players per room: {MAX_PLAYERS}", flush=True)
    print(f"Concurrent request workers: {MAX_THREADS}", flush=True)
    print("Quiz storage: host browser and JSON backups", flush=True)
    print("Live game storage: temporary server memory", flush=True)
    print("Live rooms are lost on restart.", flush=True)
    print("=" * 60, flush=True)

    try:

        SERVER.serve_forever(
            poll_interval=0.25
        )

    finally:

        STOP_EVENT.set()

        SERVER.server_close()

        worker.join(timeout=2)

        print("QuizRush server stopped.", flush=True)

    return 0


if __name__ == "__main__":
    sys.exit(main())