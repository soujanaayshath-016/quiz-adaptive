import os
import random
import re
import sqlite3
import smtplib
import time
import uuid
import csv
from email.message import EmailMessage
from io import BytesIO, StringIO
from datetime import datetime
from functools import wraps
from pathlib import Path

from itsdangerous import BadSignature, SignatureExpired, URLSafeTimedSerializer
from flask import (
    Flask,
    abort,
    flash,
    jsonify,
    redirect,
    render_template,
    request,
    send_file,
    send_from_directory,
    session,
    url_for,
)
from flask_login import (
    LoginManager,
    UserMixin,
    current_user,
    login_required,
    login_user,
    logout_user,
)
from PyPDF2 import PdfReader
from PyPDF2.errors import PdfReadError
import pymupdf as fitz
from werkzeug.utils import secure_filename
from werkzeug.security import check_password_hash, generate_password_hash


app = Flask(__name__)
app.config["SECRET_KEY"] = os.environ.get("SECRET_KEY", "dev-key-change-me")
app.config["DATABASE"] = Path(__file__).with_name("quiz.db")
app.config["UPLOAD_FOLDER"] = Path(__file__).with_name("static") / "uploads"
app.config["MAX_CONTENT_LENGTH"] = 16 * 1024 * 1024
app.config["MAIL_SERVER"] = os.environ.get("MAIL_SERVER")
app.config["MAIL_PORT"] = int(os.environ.get("MAIL_PORT", "587"))
app.config["MAIL_USERNAME"] = os.environ.get("MAIL_USERNAME")
app.config["MAIL_PASSWORD"] = os.environ.get("MAIL_PASSWORD")
app.config["MAIL_FROM"] = os.environ.get("MAIL_FROM")


def format_datetime(dt_str):
    if not dt_str:
        return dt_str
    for date_format in (
        "%Y-%m-%d %H:%M:%S",
        "%Y-%m-%d %H:%M",
        "%Y-%m-%dT%H:%M:%S",
        "%Y-%m-%d",
    ):
        try:
            parsed = datetime.strptime(dt_str, date_format)
            formatted = parsed.strftime("%Y-%m-%d, %I:%M %p")
            return formatted.replace(", 0", ", ", 1)
        except (TypeError, ValueError):
            continue
    return dt_str


app.jinja_env.filters["format_datetime"] = format_datetime


def clean_question_prefix(question):
    return re.sub(
        r"^\s*Consider\s+(?:this|the)\s+"
        r"(?:(?:computer[- ]network\s+)?(?:following\s+)?"
        r"(?:definition|concept|description)\s*:\s*)",
        "",
        question or "",
        flags=re.IGNORECASE,
    )


app.jinja_env.filters["clean_question_prefix"] = clean_question_prefix

login_manager = LoginManager()
login_manager.login_view = "login"
login_manager.init_app(app)

SUBJECTS = (
    "Research Methodology",
    "Computer Networks",
    "Artificial Intelligence",
    "Theory of Computation",
    "Software Engineering",
    "EVS",
)
CODE_SUBJECTS = frozenset(
    {
        "Computer Networks",
        "Artificial Intelligence",
        "Theory of Computation",
        "Software Engineering",
    }
)
DIFFICULTIES = ("Easy", "Medium", "Hard")
STOP_WORDS = {
    "a", "about", "above", "after", "again", "against", "all", "also",
    "am", "an", "and", "any", "are", "as", "at", "be", "because", "been",
    "before", "being", "below", "between", "both", "but", "by", "can",
    "could", "did", "do", "does", "doing", "down", "during", "each", "few",
    "for", "from", "further", "had", "has", "have", "having", "he", "her",
    "here", "hers", "him", "his", "how", "i", "if", "in", "into", "is",
    "it", "its", "itself", "just", "like", "many", "me", "more", "most",
    "my", "myself", "new",
    "no", "nor", "not", "of", "off", "on", "once", "only", "or", "other",
    "our", "ours", "out", "over", "own", "same", "she", "should", "so",
    "some", "such", "than", "that", "the", "their", "theirs", "them",
    "then", "there", "these", "they", "this", "those", "through", "to",
    "too", "under", "until", "up", "very", "was", "we", "were", "what",
    "when", "where", "which", "while", "who", "whom", "why", "will",
    "used", "using", "with", "would", "you", "your",
}


class User(UserMixin):
    def __init__(self, row):
        self.id = row["id"]
        self.name = row["name"]
        self.email = row["email"]
        self.role = row["role"]


def get_connection():
    connection = sqlite3.connect(
        app.config["DATABASE"],
        timeout=30,
        check_same_thread=False,
    )
    connection.row_factory = sqlite3.Row
    connection.execute("PRAGMA busy_timeout = 30000")
    connection.execute("PRAGMA foreign_keys = ON")
    return connection


def init_db():
    connection = get_connection()
    try:
        connection.execute("PRAGMA journal_mode = WAL")
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS users (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL,
                usn TEXT UNIQUE,
                staff_id TEXT UNIQUE,
                email TEXT NOT NULL UNIQUE,
                password_hash TEXT NOT NULL,
                role TEXT NOT NULL CHECK (role IN ('student', 'teacher')),
                branch TEXT,
                semester INTEGER,
                subject_handling TEXT
            )
            """
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS subjects (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL UNIQUE
            )
            """
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS pdf_notes (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                teacher_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
                subject TEXT NOT NULL,
                module_number INTEGER NOT NULL CHECK (module_number BETWEEN 1 AND 5),
                pdf_filename TEXT NOT NULL,
                extracted_text TEXT NOT NULL DEFAULT '',
                upload_date TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
            )
            """
        )
        pdf_columns = {
            row["name"] for row in connection.execute("PRAGMA table_info(pdf_notes)")
        }
        if "extracted_text" not in pdf_columns:
            connection.execute(
                "ALTER TABLE pdf_notes ADD COLUMN extracted_text TEXT NOT NULL DEFAULT ''"
            )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS pdf_figures (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                pdf_note_id INTEGER NOT NULL REFERENCES pdf_notes(id) ON DELETE CASCADE,
                subject TEXT NOT NULL,
                module_number INTEGER NOT NULL CHECK (module_number BETWEEN 1 AND 5),
                figure_number TEXT NOT NULL,
                figure_caption TEXT NOT NULL,
                image_path TEXT NOT NULL,
                page_number INTEGER NOT NULL,
                UNIQUE (pdf_note_id, figure_number)
            )
            """
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS login_events (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                student_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
                logged_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
            )
            """
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS quiz_attempts (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                student_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
                subject TEXT NOT NULL,
                module_number INTEGER NOT NULL DEFAULT 1,
                score REAL NOT NULL,
                total INTEGER NOT NULL DEFAULT 0,
                date TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
            )
            """
        )
        attempt_columns = {
            row["name"] for row in connection.execute("PRAGMA table_info(quiz_attempts)")
        }
        if "module_number" not in attempt_columns:
            connection.execute(
                "ALTER TABLE quiz_attempts ADD COLUMN module_number INTEGER NOT NULL DEFAULT 1"
            )
        if "total" not in attempt_columns:
            connection.execute(
                "ALTER TABLE quiz_attempts ADD COLUMN total INTEGER NOT NULL DEFAULT 0"
            )
        if "date" not in attempt_columns:
            connection.execute("ALTER TABLE quiz_attempts ADD COLUMN date TEXT")
            if "taken_at" in attempt_columns:
                connection.execute(
                    """
                    UPDATE quiz_attempts
                    SET date = COALESCE(taken_at, CURRENT_TIMESTAMP)
                    WHERE date IS NULL
                    """
                )
            else:
                connection.execute(
                    "UPDATE quiz_attempts SET date = CURRENT_TIMESTAMP WHERE date IS NULL"
                )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS login_history (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
                login_time TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
            )
            """
        )
        connection.execute(
            """
            INSERT INTO login_history (user_id, login_time)
            SELECT event.student_id, event.logged_at
            FROM login_events AS event
            WHERE NOT EXISTS (
                SELECT 1 FROM login_history AS history
                WHERE history.user_id = event.student_id
                  AND history.login_time = event.logged_at
            )
            """
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS questions (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                subject TEXT NOT NULL,
                module_number INTEGER NOT NULL CHECK (module_number BETWEEN 1 AND 5),
                topic TEXT NOT NULL,
                difficulty TEXT NOT NULL CHECK (difficulty IN ('Easy', 'Medium', 'Hard')),
                question TEXT NOT NULL,
                option1 TEXT NOT NULL,
                option2 TEXT NOT NULL,
                option3 TEXT NOT NULL,
                option4 TEXT NOT NULL,
                correct_answer TEXT NOT NULL CHECK (
                    correct_answer IN ('option1', 'option2', 'option3', 'option4')
                ),
                explanation TEXT NOT NULL,
                from_pdf INTEGER NOT NULL DEFAULT 0,
                teacher_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
                approved INTEGER NOT NULL DEFAULT 1,
                pdf_note_id INTEGER REFERENCES pdf_notes(id) ON DELETE SET NULL,
                question_type TEXT NOT NULL DEFAULT 'theory'
                    CHECK (question_type IN ('theory', 'code', 'diagram', 'scenario')),
                figure_text TEXT,
                figure_page INTEGER,
                figure_caption TEXT,
                figure_number TEXT
            )
            """
        )
        question_columns = {
            row["name"] for row in connection.execute("PRAGMA table_info(questions)")
        }
        if "pdf_note_id" not in question_columns:
            connection.execute(
                "ALTER TABLE questions ADD COLUMN pdf_note_id INTEGER REFERENCES pdf_notes(id) ON DELETE SET NULL"
            )
        if "question_type" not in question_columns:
            connection.execute(
                """
                ALTER TABLE questions
                ADD COLUMN question_type TEXT NOT NULL DEFAULT 'theory'
                CHECK (question_type IN ('theory', 'code', 'diagram', 'scenario'))
                """
            )
        question_schema = connection.execute(
            "SELECT sql FROM sqlite_master WHERE type = 'table' AND name = 'questions'"
        ).fetchone()["sql"]
        if "'diagram'" not in question_schema or "'scenario'" not in question_schema:
            connection.commit()
            connection.execute("PRAGMA foreign_keys = OFF")
            connection.execute("BEGIN")
            connection.execute(
                """
                CREATE TABLE questions_new (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                subject TEXT NOT NULL,
                module_number INTEGER NOT NULL CHECK (module_number BETWEEN 1 AND 5),
                topic TEXT NOT NULL,
                difficulty TEXT NOT NULL CHECK (difficulty IN ('Easy', 'Medium', 'Hard')),
                question TEXT NOT NULL,
                option1 TEXT NOT NULL,
                option2 TEXT NOT NULL,
                option3 TEXT NOT NULL,
                option4 TEXT NOT NULL,
                correct_answer TEXT NOT NULL CHECK (
                    correct_answer IN ('option1', 'option2', 'option3', 'option4')
                ),
                explanation TEXT NOT NULL,
                from_pdf INTEGER NOT NULL DEFAULT 0,
                teacher_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
                approved INTEGER NOT NULL DEFAULT 1,
                pdf_note_id INTEGER REFERENCES pdf_notes(id) ON DELETE SET NULL,
                question_type TEXT NOT NULL DEFAULT 'theory'
                    CHECK (question_type IN ('theory', 'code', 'diagram', 'scenario')),
                figure_text TEXT,
                figure_page INTEGER,
                figure_caption TEXT,
                figure_number TEXT
                )
                """
            )
            connection.execute(
                """
                INSERT INTO questions_new
                (id, subject, module_number, topic, difficulty, question,
                 option1, option2, option3, option4, correct_answer,
                 explanation, from_pdf, teacher_id, approved, pdf_note_id,
                 question_type, figure_text, figure_page, figure_caption,
                 figure_number)
                SELECT id, subject, module_number, topic, difficulty, question,
                   option1, option2, option3, option4, correct_answer,
                   explanation, from_pdf, teacher_id, approved, pdf_note_id,
                   CASE WHEN question_type IN ('theory', 'code', 'diagram', 'scenario')
                        THEN question_type ELSE 'theory' END,
                   NULL, NULL, NULL, NULL
                FROM questions
                """
            )
            connection.execute("DROP TABLE questions")
            connection.execute("ALTER TABLE questions_new RENAME TO questions")
            connection.commit()
            connection.execute("PRAGMA foreign_keys = ON")
        question_columns = {
            row["name"] for row in connection.execute("PRAGMA table_info(questions)")
        }
        for column_name, column_type in (
            ("figure_text", "TEXT"),
            ("figure_page", "INTEGER"),
            ("figure_caption", "TEXT"),
            ("figure_number", "TEXT"),
        ):
            if column_name not in question_columns:
                connection.execute(
                    "ALTER TABLE questions ADD COLUMN {} {}".format(
                        column_name, column_type
                    )
                )
        connection.execute(
            """
            UPDATE questions SET question_type = 'theory'
            WHERE subject NOT IN ({})
              AND question_type IN ('code', 'diagram')
            """.format(", ".join("?" for _ in CODE_SUBJECTS)),
            tuple(CODE_SUBJECTS),
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS student_seen_questions (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                student_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
                question_id INTEGER NOT NULL REFERENCES questions(id) ON DELETE CASCADE,
                subject TEXT NOT NULL,
                module_number INTEGER NOT NULL CHECK (module_number BETWEEN 1 AND 5),
                UNIQUE (student_id, question_id)
            )
            """
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS quiz_responses (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                attempt_id INTEGER NOT NULL REFERENCES quiz_attempts(id) ON DELETE CASCADE,
                question_id INTEGER REFERENCES questions(id) ON DELETE SET NULL,
                topic TEXT NOT NULL,
                selected_option TEXT,
                correct INTEGER NOT NULL CHECK (correct IN (0, 1)),
                answered_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
            )
            """
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS student_answers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                student_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
                student_name TEXT NOT NULL,
                usn TEXT,
                subject TEXT NOT NULL,
                module_number INTEGER NOT NULL CHECK (module_number BETWEEN 1 AND 5),
                question_id INTEGER REFERENCES questions(id) ON DELETE SET NULL,
                question_text TEXT NOT NULL,
                question_number INTEGER NOT NULL DEFAULT 0,
                student_selected_option TEXT,
                correct_option TEXT NOT NULL,
                topic TEXT NOT NULL DEFAULT '',
                is_correct INTEGER NOT NULL CHECK (is_correct IN (0, 1)),
                time_taken REAL NOT NULL DEFAULT 0,
                attempt_date TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
                attempt_id INTEGER REFERENCES quiz_attempts(id) ON DELETE CASCADE
            )
            """
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS points (
                user_id INTEGER PRIMARY KEY REFERENCES users(id) ON DELETE CASCADE,
                total INTEGER NOT NULL DEFAULT 0 CHECK (total >= 0)
            )
            """
        )
        connection.execute(
            """
            INSERT OR IGNORE INTO points (user_id, total)
            SELECT student_id, SUM(is_correct) * 10
            FROM student_answers
            GROUP BY student_id
            """
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS cheating_logs (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                student_id INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
                subject TEXT NOT NULL,
                module_number INTEGER NOT NULL CHECK (module_number BETWEEN 1 AND 5),
                event_type TEXT NOT NULL,
                logged_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
                attempt_id INTEGER REFERENCES quiz_attempts(id) ON DELETE CASCADE
            )
            """
        )
        connection.execute(
            """
            CREATE TABLE IF NOT EXISTS app_metadata (
                key TEXT PRIMARY KEY,
                value TEXT NOT NULL
            )
            """
        )
        answer_columns = {
            row["name"] for row in connection.execute("PRAGMA table_info(student_answers)")
        }
        if "topic" not in answer_columns:
            connection.execute(
                "ALTER TABLE student_answers ADD COLUMN topic TEXT NOT NULL DEFAULT ''"
            )
        if "question_number" not in answer_columns:
            connection.execute(
                "ALTER TABLE student_answers ADD COLUMN question_number INTEGER NOT NULL DEFAULT 0"
            )
        cheating_columns = {
            row["name"] for row in connection.execute("PRAGMA table_info(cheating_logs)")
        }
        if "attempt_id" not in cheating_columns:
            connection.execute(
                "ALTER TABLE cheating_logs ADD COLUMN attempt_id INTEGER "
                "REFERENCES quiz_attempts(id) ON DELETE CASCADE"
            )
        connection.execute(
            "CREATE INDEX IF NOT EXISTS idx_questions_quiz "
            "ON questions(subject, module_number, approved, difficulty)"
        )
        connection.execute(
            "CREATE INDEX IF NOT EXISTS idx_attempt_student_subject "
            "ON quiz_attempts(student_id, subject)"
        )
        connection.execute(
            "CREATE INDEX IF NOT EXISTS idx_seen_student_module "
            "ON student_seen_questions(student_id, subject, module_number)"
        )
        connection.execute(
            "CREATE INDEX IF NOT EXISTS idx_student_answers_attempt "
            "ON student_answers(attempt_id, id)"
        )
        connection.executemany(
            "INSERT OR IGNORE INTO subjects (name) VALUES (?)",
            ((subject,) for subject in SUBJECTS),
        )
        connection.commit()
    finally:
        connection.close()
    Path(app.config["UPLOAD_FOLDER"]).mkdir(parents=True, exist_ok=True)
    refresh_legacy_pdf_questions()
    backfill_existing_pdf_figures()


def extract_code_blocks(text):
    code_line_pattern = re.compile(
        r"^(?:#(?:include|define|pragma)\b|(?:import|from)\s+\w+|"
        r"(?:def|class)\s+\w+|(?:public|private|static|const|int|void|char|"
        r"float|double|bool|string|String|auto)\b|(?:if|for|while|return|"
        r"else|switch|case|break|continue)\b)",
        re.IGNORECASE,
    )
    function_call_pattern = re.compile(
        r"^[A-Za-z_]\w*\s*\([^)]*\)\s*;?$"
    )
    assignment_pattern = re.compile(
        r"^(?:(?:const|int|char|float|double|bool|string|String|auto)\s+)?"
        r"[A-Za-z_]\w*\s*=(?!=)\s*.+;?$"
    )
    blocks = []
    current_lines = []

    def finish_block():
        nonlocal current_lines
        lines = [line.rstrip() for line in current_lines]
        while lines and not lines[0].strip():
            lines.pop(0)
        while lines and not lines[-1].strip():
            lines.pop()
        code_lines = [line for line in lines if line.strip()]
        block = "\n".join(lines).strip()
        if len(code_lines) >= 2 and len(block) >= 20:
            normalized = re.sub(r"\s+", " ", block).casefold()
            if normalized not in {re.sub(r"\s+", " ", item).casefold() for item in blocks}:
                blocks.append(block)
        current_lines = []

    for line in text.expandtabs(4).splitlines():
        stripped = line.strip()
        is_code = bool(
            stripped
            and len(stripped) <= 240
            and (
                code_line_pattern.match(stripped)
                or function_call_pattern.match(stripped)
                or assignment_pattern.match(stripped)
                or re.search(r"(?:==|!=|<=|>=|->|-->|→|::|\+\+|--|[;{}])", stripped)
            )
        )
        if is_code:
            current_lines.append(line)
        elif not stripped and current_lines:
            current_lines.append("")
        else:
            finish_block()
    finish_block()
    return blocks


def sentence_keywords(sentence):
    return {
        word.casefold()
        for word in re.findall(r"\b[A-Za-z][A-Za-z'-]{2,}\b", sentence)
        if word.casefold() not in STOP_WORDS
    }


def _options_are_near_duplicates(options):
    normalized = [
        set(re.findall(r"\b[a-z0-9]+\b", option.casefold()))
        for option in options
    ]
    for index, first in enumerate(normalized):
        for second in normalized[index + 1:]:
            union = first | second
            if not union or len(first & second) / len(union) >= 0.8:
                return True
    return False


def _question_passes_quality_rules(question, options, source_sentence=None):
    if len(options) != 4 or len({option.casefold() for option in options}) != 4:
        return False
    if re.search(
        r"described by the PDF|in the situation|best describes how|applies in|"
        r"which of the following is (?:correct|true|false) about|"
        r"which option best (?:explains|describes) (?:the concept|how)|"
        r"which option accurately restates|"
        r"what result does this example demonstrate|"
        r"which (?:action|data|components) does \w+ (?:allow|include|transmit)|"
        r"what is (?:the )?[A-Z][\w -]{1,45}\?",
        question,
        re.IGNORECASE,
    ):
        return False
    if source_sentence and source_sentence.casefold() not in question.casefold():
        return False
    if any(
        len(option.split()) > 25
        or re.match(r"^(?:Network Criteria|Data Flow|For example)\b", option, re.I)
        for option in options
    ):
        return False
    if _options_are_near_duplicates(options):
        return False
    sentence_options = [option.rstrip().endswith((".", "!", "?")) for option in options]
    if any(sentence_options) and not all(sentence_options):
        return False
    return len(question.split()) >= 12


def _clean_definition_term(term):
    term = re.sub(r"^[\W\d_]+", "", term, flags=re.UNICODE)
    term = re.sub(r"^(?:o|bullet)\s+", "", term, flags=re.IGNORECASE)
    term = re.sub(r"\s*-\s*", "-", term)
    term = re.sub(r"\bAppl\s+ication\b", "Application", term, flags=re.IGNORECASE)
    term = re.sub(r"\bThroug\w*\s+put\b", "Throughput", term, flags=re.IGNORECASE)
    term = re.sub(r"\bPacke\s+t\b", "Packet", term, flags=re.IGNORECASE)
    term = re.sub(r"\bExampl\s+e\b", "Example", term, flags=re.IGNORECASE)
    term = re.sub(r"\bScena\s+rio\b", "Scenario", term, flags=re.IGNORECASE)
    return re.sub(r"\s+", " ", term).strip(" :-\u2022\uf0b7\uf0a7")


def _normalize_pdf_text_fragments(text):
    replacements = (
        (r"\bdirectio\s+ns\b", "directions"),
        (r"\btransmi\s+ssion\b", "transmission"),
        (r"\btransmi\s+tted\b", "transmitted"),
        (r"\bpixe\s+l\b", "pixel"),
        (r"\bAppl\s+ication\b", "Application"),
        (r"\bThroug\w*\s+put\b", "Throughput"),
        (r"\bPacke\s+t\b", "Packet"),
        (r"\bExampl\s+e\b", "Example"),
        (r"\bScena\s+rio\b", "Scenario"),
        (r"\bdi\s+fferent\b", "different"),
        (r"\bwith\s+out\b", "without"),
        (r"\bb\s+e\b", "be"),
        (r"\breal\s+-\s*time\b", "real-time"),
        (r"\bwalkie\s+-\s*talkie\b", "walkie-talkie"),
    )
    for pattern, replacement in replacements:
        text = re.sub(pattern, replacement, text, flags=re.IGNORECASE)
    return re.sub(r"[\ufffd\uf0a7\uf0b7\uf0a8\uf0a9]", " ", text)


def extract_pdf_definition_entries(text):
    heading_pattern = re.compile(
        r"^\s*(?:[\u2022•\uf0b7\uf0a7o-]\s*)?"
        r"(?:\d+(?:\.\d+)*[.)]?\s*)?"
        r"(?P<term>[A-Z][A-Za-z0-9/&() \-]{1,55}?)\s*:\s*"
        r"(?P<definition>.+?)\s*$"
    )
    excluded_terms = {
        "advantages", "disadvantages", "example", "figure", "module", "table",
        "network criteria", "characteristics", "first scenario", "second scenario",
        "third scenario",
    }
    entries = []
    seen = set()
    text = _normalize_pdf_text_fragments(text)
    has_page_numbers = "\f" in text
    for page_number, page_text in enumerate(text.split("\f"), start=1):
        lines = page_text.splitlines()
        for line_index, line in enumerate(lines):
            match = heading_pattern.match(line)
            if not match:
                continue
            term = _clean_definition_term(match.group("term"))
            if (
                not term
                or term.casefold() in excluded_terms
                or len(term.split()) > 5
                or re.search(
                    r"\b(?:has|have|is|are|was|were|can|must|should|includes?|"
                    r"involves?|provides?|consists?|refers?)\b",
                    term,
                    re.IGNORECASE,
                )
                or re.search(r"\b[A-Za-z]\b", term)
            ):
                continue
            definition = match.group("definition").strip()
            for continuation in lines[line_index + 1:line_index + 4]:
                continuation = continuation.strip()
                if (
                    not continuation
                    or heading_pattern.match(continuation)
                    or re.match(r"^(?:Figure|Fig\.|Table|MODULE)\b", continuation, re.I)
                ):
                    break
                if re.search(r"[.!?)]$", definition):
                    break
                definition = "{} {}".format(definition, continuation)
                if re.search(r"[.!?)]$", definition):
                    break
            definition = re.sub(r"\s+", " ", definition)
            definition = re.sub(
                r"^{}\s*[:\-]?\s*".format(re.escape(term)),
                "",
                definition,
                flags=re.IGNORECASE,
            )
            definition = re.sub(
                r"^(?:refers to|means|is defined as)\s+",
                "",
                definition,
                flags=re.IGNORECASE,
            ).strip(" \t:;.-")
            if len(sentence_keywords(definition)) < 3:
                continue
            key = (term.casefold(), definition.casefold())
            if key in seen:
                continue
            seen.add(key)
            entries.append(
                {
                    "topic": term,
                    "definition": definition[:500],
                    "figure_page": page_number if has_page_numbers else None,
                }
            )

        normalized_page = re.sub(r"\s+", " ", page_text)
        sentence_pattern = re.compile(
            r"(?P<term>[A-Z][A-Za-z0-9/&() \-]{1,50}?)\s+"
            r"(?:refers to|means|is defined as|is the process of)\s+"
            r"(?P<definition>[^.!?]{12,240}[.!?])"
        )
        for match in sentence_pattern.finditer(normalized_page):
            term = _clean_definition_term(match.group("term"))
            definition = match.group("definition").strip()
            if (
                not term
                or len(term.split()) > 7
                or len(sentence_keywords(definition)) < 3
            ):
                continue
            key = (term.casefold(), definition.casefold())
            if key in seen:
                continue
            seen.add(key)
            entries.append(
                {
                    "topic": term,
                    "definition": definition[:500],
                    "figure_page": page_number if has_page_numbers else None,
                }
            )
    return entries


def definition_question_drafts(entries, figure_contexts=None):
    figure_contexts = figure_contexts or []
    drafts = []
    unique_entries = {}
    for entry in entries:
        unique_entries.setdefault(entry["topic"].casefold(), entry)
    entries = list(unique_entries.values())
    for entry_index, entry in enumerate(entries):
        definition_keywords = sentence_keywords(entry["definition"])
        alternatives = []
        for candidate_index, candidate in enumerate(entries):
            if candidate["topic"].casefold() == entry["topic"].casefold():
                continue
            distance = abs(candidate_index - entry_index)
            if distance > 5:
                continue
            if (
                len(candidate["topic"].split()) > 5
                or re.search(
                    r"\b(?:has|have|is|are|was|were|can|must|should|includes?|"
                    r"involves?|provides?|consists?|refers?)\b",
                    candidate["topic"],
                    re.IGNORECASE,
                )
            ):
                continue
            overlap = len(
                definition_keywords & sentence_keywords(candidate["definition"])
            )
            alternatives.append((overlap, distance, candidate["topic"]))
        alternatives.sort(
            key=lambda candidate: (
                candidate[1],
                -candidate[0],
                candidate[2].casefold(),
            )
        )
        options = [entry["topic"]]
        for _, _, candidate in alternatives:
            if candidate.casefold() not in {option.casefold() for option in options}:
                options.append(candidate)
            if len(options) == 4:
                break
        if len(options) != 4 or _options_are_near_duplicates(options):
            continue
        definition = entry["definition"].strip(" .")
        question = "Which key term is defined by the following statement: {}?".format(
            definition
        )
        figure = next(
            (
                item for item in figure_contexts
                if item["figure_page"] is not None
                and item["figure_page"] == entry["figure_page"]
                and sentence_keywords(
                    "{} {}".format(item["figure_caption"], item["figure_text"])
                ) & definition_keywords
            ),
            None,
        )
        if figure:
            if "data flow" in figure["figure_caption"].casefold():
                figure["figure_text"] = (
                    "The PDF caption identifies this as a data-flow modes figure."
                )
            location = (
                " on PDF page {}".format(figure["figure_page"])
                if figure["figure_page"] is not None
                else ""
            )
            question = "Look at {}{}. {} {}".format(
                figure["figure_caption"],
                location,
                figure["figure_text"],
                question,
            )
        if not _question_passes_quality_rules(question, options):
            continue
        random.shuffle(options)
        draft = {
            "topic": entry["topic"],
            "difficulty": "Medium",
            "question": question,
            "option1": options[0],
            "option2": options[1],
            "option3": options[2],
            "option4": options[3],
            "correct_answer": "option{}".format(options.index(entry["topic"]) + 1),
            "explanation": "The PDF defines {} as: {}".format(
                entry["topic"], definition
            ),
            "question_type": "theory",
            "figure_text": figure["figure_text"] if figure else None,
            "figure_page": figure["figure_page"] if figure else None,
            "figure_caption": figure["figure_caption"] if figure else None,
            "figure_number": figure["figure_number"] if figure else None,
        }
        drafts.append(draft)
    return drafts


def _code_output(block):
    output = []
    for match in re.finditer(
        r"\b(?:print|printf)\s*\(\s*(['\"])(.*?)\1\s*\)", block, re.DOTALL
    ):
        output.append(match.group(2))
    return "\n".join(output) if output else None


def code_question_drafts(blocks):
    outputs = [(block, _code_output(block)) for block in blocks]
    outputs = [(block, output) for block, output in outputs if output is not None]
    distinct_outputs = list(dict.fromkeys(output for _, output in outputs))
    if len(distinct_outputs) < 4:
        return []
    drafts = []
    for block, answer in outputs:
        distractors = [output for output in distinct_outputs if output != answer][:3]
        if len(distractors) < 3:
            continue
        options = distractors + [answer]
        random.shuffle(options)
        drafts.append(
            {
                "topic": "Code Example",
                "difficulty": "Medium",
                "question": "What will be output of this code?\n\n{}".format(block),
                "option1": options[0],
                "option2": options[1],
                "option3": options[2],
                "option4": options[3],
                "correct_answer": "option{}".format(options.index(answer) + 1),
                "explanation": "The output is determined by the code snippet in the PDF.",
                "question_type": "code",
            }
        )
    return drafts


def extract_figure_contexts(text):
    contexts = []
    text = _normalize_pdf_text_fragments(text)
    pages = text.split("\f")
    figure_pattern = re.compile(
        r"\b(Fig(?:ure)?\.?\s*\d+(?:\.\d+)?)\s*[:.\-–]?\s*([^\r\n]{4,180})",
        re.IGNORECASE,
    )
    seen_captions = set()
    for page_number, page_text in enumerate(pages, start=1):
        for match in figure_pattern.finditer(page_text):
            number_match = re.search(r"\d+(?:\.\d+)?", match.group(1))
            caption = re.split(
                r"\s+(?:\d+\.\s+[A-Z]|o\s+[A-Z])",
                match.group(2),
                maxsplit=1,
            )[0]
            caption = re.sub(r"\s+", " ", caption).strip(" .:-–")
            if len(caption.split()) < 2:
                continue
            caption_key = "{} {}".format(match.group(1), caption).casefold()
            if caption_key in seen_captions:
                continue
            seen_captions.add(caption_key)
            following_text = page_text[match.end():match.end() + 700]
            preceding_text = page_text[max(0, match.start() - 700):match.start()]
            caption_keywords = sentence_keywords(caption) - {
                "figure", "topology", "fully", "connected", "device", "devices",
            }
            description_options = []
            for priority, surrounding_text in enumerate(
                (following_text, preceding_text)
            ):
                sentences = re.split(
                    r"(?<=[.!?])\s+", re.sub(r"\s+", " ", surrounding_text)
                )
                candidates = [
                    sentence.strip(" \f")
                    for sentence in sentences
                    if len(sentence.split()) >= 6
                    and len(sentence) <= 280
                    and not re.search(
                        r"\b(?:Figure|Fig\.|RNSIT|Devaraju)\b", sentence, re.I
                    )
                ]
                if candidates:
                    overlap = max(
                        (
                            len(caption_keywords & sentence_keywords(candidate))
                            for candidate in candidates
                        ),
                        default=0,
                    )
                    description_options.append(
                        (overlap, -priority, " ".join(candidates[:2]))
                    )
            description = (
                max(description_options)[2] if description_options else ""
            )
            if not description:
                description = caption
            contexts.append(
                {
                    "figure_number": number_match.group(0) if number_match else None,
                    "figure_text": description[:320],
                    "figure_page": page_number if "\f" in text else None,
                    "figure_caption": "{} - {}".format(match.group(1), caption),
                }
            )
    return contexts


def diagram_question_drafts(text, variation=0):
    text = _normalize_pdf_text_fragments(text)
    contexts = extract_figure_contexts(text)
    definitions = extract_pdf_definition_entries(text)
    if not contexts:
        return []
    topology_names = list(dict.fromkeys(
        "{} topology".format(match.group(1).title())
        for match in re.finditer(
            r"\b(Mesh|Star|Bus|Ring|Tree|Hybrid|Point[- ]to[- ]Point)\s+Topology\b",
            text,
            re.IGNORECASE,
        )
    ))
    if len(topology_names) < 4:
        return []

    drafts = []
    for figure in contexts:
        caption_topology = re.search(
            r"\b(Mesh|Star|Bus|Ring|Tree|Hybrid|Point[- ]to[- ]Point)\s+Topology\b",
            figure["figure_caption"],
            re.IGNORECASE,
        )
        if not caption_topology:
            continue
        answer = "{} topology".format(caption_topology.group(1).title())
        definition = next(
            (
                entry["definition"] for entry in definitions
                if entry["topic"].casefold()
                == "{} topology".format(caption_topology.group(1)).casefold()
            ),
            None,
        )
        if definition:
            figure["figure_text"] = definition
        options = [answer] + [
            name for name in topology_names if name.casefold() != answer.casefold()
        ][:3]
        if len(options) != 4:
            continue
        location = (
            " on PDF page {}".format(figure["figure_page"])
            if figure["figure_page"] is not None
            else ""
        )
        question = "Look at {}{}. {} Which network topology does this figure show?".format(
            figure["figure_caption"],
            location,
            figure["figure_text"],
        )
        if not _question_passes_quality_rules(question, options):
            continue
        shuffled = list(options)
        random.shuffle(shuffled)
        drafts.append(
            {
                "topic": "Network Topologies",
                "difficulty": "Medium",
                "question": question,
                "option1": shuffled[0],
                "option2": shuffled[1],
                "option3": shuffled[2],
                "option4": shuffled[3],
                "correct_answer": "option{}".format(shuffled.index(answer) + 1),
                "explanation": "The figure caption and description are extracted from the PDF.",
                "question_type": "diagram",
                **figure
            }
        )
    return drafts


def scenario_question_drafts(text, figure_contexts=None):
    figure_contexts = figure_contexts or []
    text = _normalize_pdf_text_fragments(text)
    mode_options = [
        label for label, pattern in (
            ("Simplex", r"\bsimplex\b"),
            ("Half-duplex", r"\bhalf[\s-]*duplex\b"),
            ("Full-duplex", r"\bfull[\s-]*duplex\b"),
            ("Multiplex", r"\bmultiplex\b"),
        )
        if re.search(pattern, text, re.IGNORECASE)
    ]
    if "Multiplex" not in mode_options and re.search(
        r"\bmultiplexing\b", text, re.IGNORECASE
    ):
        mode_options.append("Multiplexing")
    if len(mode_options) != 4:
        return []

    drafts = []
    covered_modes = set()
    for page_number, page_text in enumerate(text.split("\f"), start=1):
        sentences = re.split(r"(?<=[.!?])\s+", re.sub(r"\s+", " ", page_text))
        for sentence in sentences:
            if not re.search(r"\bwalkie[\s-]*talkie\b", sentence, re.IGNORECASE):
                continue
            if not re.search(r"\bboth directio\s*ns\b", sentence, re.IGNORECASE):
                continue
            if not re.search(
                r"\b(?:one at a time|one person can speak at a time)\b",
                sentence,
                re.IGNORECASE,
            ):
                continue
            question = (
                "{} Which data-flow mode is illustrated by this example?"
            ).format(sentence.strip())
            figure = next(
                (
                    item for item in figure_contexts
                    if (
                        item["figure_page"] == page_number
                        or item["figure_page"] is None
                        and "data flow" in item["figure_caption"].casefold()
                    )
                    and (
                        "data flow" in item["figure_caption"].casefold()
                        or sentence_keywords(sentence)
                        & sentence_keywords(
                            "{} {}".format(
                                item["figure_caption"], item["figure_text"]
                            )
                        )
                    )
                ),
                None,
            )
            if figure:
                if "data flow" in figure["figure_caption"].casefold():
                    figure["figure_text"] = (
                        "The PDF caption identifies this as a data-flow modes figure."
                    )
                location = (
                    " on PDF page {}".format(figure["figure_page"])
                    if figure["figure_page"] is not None
                    else ""
                )
                question = "Look at {}{}. {} {}".format(
                    figure["figure_caption"],
                    location,
                    figure["figure_text"],
                    question,
                )
            if not _question_passes_quality_rules(question, mode_options):
                continue
            options = list(mode_options)
            random.shuffle(options)
            drafts.append(
                {
                    "topic": "Data Flow",
                    "difficulty": "Medium",
                    "question": question,
                    "option1": options[0],
                    "option2": options[1],
                    "option3": options[2],
                    "option4": options[3],
                    "correct_answer": "option{}".format(
                        options.index("Half-duplex") + 1
                    ),
                    "explanation": "The PDF states: {}".format(sentence.strip()),
                    "question_type": "scenario",
                    "figure_text": figure["figure_text"] if figure else None,
                    "figure_page": figure["figure_page"] if figure else None,
                    "figure_caption": figure["figure_caption"] if figure else None,
                    "figure_number": figure["figure_number"] if figure else None,
                }
            )
            covered_modes.add("half duplex")

    mode_names = {
        "simplex": "Simplex",
        "half duplex": "Half-duplex",
        "full duplex": "Full-duplex",
    }
    for entry in extract_pdf_definition_entries(text):
        normalized_term = re.sub(r"[-\s]+", " ", entry["topic"].casefold()).strip()
        correct_option = mode_names.get(normalized_term)
        if (
            not correct_option
            or normalized_term in covered_modes
            or not re.search(r"\b(?:like|for example)\b", entry["definition"], re.I)
        ):
            continue
        question = (
            "{}. Which data-flow mode is illustrated by this example?"
        ).format(entry["definition"].strip().rstrip("."))
        figure = next(
            (
                item for item in figure_contexts
                if (
                    item["figure_page"] == entry["figure_page"]
                    or item["figure_page"] is None
                    and "data flow" in item["figure_caption"].casefold()
                )
                and "data flow" in item["figure_caption"].casefold()
            ),
            None,
        )
        if figure:
            figure["figure_text"] = (
                "The PDF caption identifies this as a data-flow modes figure."
            )
            location = (
                " on PDF page {}".format(figure["figure_page"])
                if figure["figure_page"] is not None
                else ""
            )
            question = "Look at {}{}. {} {}".format(
                figure["figure_caption"],
                location,
                figure["figure_text"],
                question,
            )
        if not _question_passes_quality_rules(question, mode_options):
            continue
        options = list(mode_options)
        random.shuffle(options)
        drafts.append(
            {
                "topic": "Data Flow",
                "difficulty": "Medium",
                "question": question,
                "option1": options[0],
                "option2": options[1],
                "option3": options[2],
                "option4": options[3],
                "correct_answer": "option{}".format(
                    options.index(correct_option) + 1
                ),
                "explanation": "The PDF defines {} as: {}".format(
                    entry["topic"], entry["definition"]
                ),
                "question_type": "scenario",
                "figure_text": figure["figure_text"] if figure else None,
                "figure_page": figure["figure_page"] if figure else None,
                "figure_caption": figure["figure_caption"] if figure else None,
                "figure_number": figure["figure_number"] if figure else None,
            }
        )
        covered_modes.add(normalized_term)
    return drafts


def generate_pdf_question_drafts(text, subject, variation=0):
    text = _normalize_pdf_text_fragments(text)
    code_blocks = extract_code_blocks(text) if subject in CODE_SUBJECTS else []
    figure_contexts = extract_figure_contexts(text)
    definitions = extract_pdf_definition_entries(text)
    drafts = definition_question_drafts(definitions, figure_contexts)
    drafts.extend(scenario_question_drafts(text, figure_contexts))
    drafts.extend(diagram_question_drafts(text, variation=variation))
    drafts.extend(code_question_drafts(code_blocks))
    unique = []
    seen = set()
    for draft in drafts:
        key = re.sub(r"\s+", " ", draft["question"]).strip().casefold()
        if key in seen:
            continue
        options = [draft["option{}".format(index)] for index in range(1, 5)]
        if draft["question_type"] != "code" and not _question_passes_quality_rules(
            draft["question"], options
        ):
            continue
        seen.add(key)
        draft.setdefault("figure_text", None)
        draft.setdefault("figure_page", None)
        draft.setdefault("figure_caption", None)
        draft.setdefault("figure_number", None)
        figure_match = re.search(
            r"\b(?:Figure|Fig\.?)\s*:?\s*(?:Figure\s*)?"
            r"(\d+(?:\.\d+)?)",
            draft["question"],
            re.IGNORECASE,
        )
        if figure_match:
            draft["figure_number"] = figure_match.group(1)
            if not draft["figure_caption"]:
                matching_figure = next(
                    (
                        figure for figure in figure_contexts
                        if figure["figure_number"] == draft["figure_number"]
                    ),
                    None,
                )
                if matching_figure:
                    draft["figure_caption"] = matching_figure["figure_caption"]
                    draft["figure_text"] = matching_figure["figure_text"]
                    draft["figure_page"] = matching_figure["figure_page"]
        unique.append(draft)
    return unique


def refresh_legacy_pdf_questions():
    connection = get_connection()
    try:
        version_row = connection.execute(
            "SELECT value FROM app_metadata WHERE key = 'pdf_question_generation_version'"
        ).fetchone()
        needs_refresh = not version_row or version_row["value"] != "13"
        previous_publication = {}
        if needs_refresh:
            old_pdf_questions = connection.execute(
                """
                SELECT pdf_note_id, approved
                FROM questions WHERE from_pdf = 1
                """
            ).fetchall()
            for question in old_pdf_questions:
                if question["pdf_note_id"] is not None:
                    previous_publication[question["pdf_note_id"]] = max(
                        previous_publication.get(question["pdf_note_id"], 0),
                        question["approved"],
                    )
        if needs_refresh:
            pdfs = connection.execute(
                """
                SELECT id AS pdf_note_id FROM pdf_notes
                WHERE TRIM(extracted_text) != ''
                """
            ).fetchall()
        else:
            pdfs = connection.execute(
                """
                SELECT DISTINCT pdf_note_id FROM questions
                WHERE from_pdf = 1 AND pdf_note_id IS NOT NULL
                  AND question LIKE 'Which term completes this statement?%'
                """
            ).fetchall()
        for pdf_row in pdfs:
            pdf = connection.execute(
                "SELECT * FROM pdf_notes WHERE id = ?", (pdf_row["pdf_note_id"],)
            ).fetchone()
            if not pdf or not pdf["extracted_text"].strip():
                continue
            existing = connection.execute(
                """
                SELECT * FROM questions
                WHERE pdf_note_id = ? AND from_pdf = 1
                ORDER BY id
                """,
                (pdf["id"],),
            ).fetchall()
            drafts = generate_pdf_question_drafts(
                pdf["extracted_text"], pdf["subject"]
            )
            published = max(
                (row["approved"] for row in existing),
                default=previous_publication.get(pdf["id"], 0),
            )
            if needs_refresh and existing:
                connection.execute(
                    "DELETE FROM questions WHERE pdf_note_id = ? AND from_pdf = 1",
                    (pdf["id"],),
                )
                existing = []
            if not drafts:
                connection.commit()
                continue
            for index, draft in enumerate(drafts):
                values = (
                    draft["topic"],
                    draft["difficulty"],
                    draft["question"],
                    draft["option1"],
                    draft["option2"],
                    draft["option3"],
                    draft["option4"],
                    draft["correct_answer"],
                    draft["explanation"],
                    draft["question_type"],
                    draft.get("figure_text"),
                    draft.get("figure_page"),
                    draft.get("figure_caption"),
                    draft.get("figure_number"),
                )
                if index < len(existing):
                    connection.execute(
                        """
                        UPDATE questions
                        SET topic = ?, difficulty = ?, question = ?,
                            option1 = ?, option2 = ?, option3 = ?, option4 = ?,
                            correct_answer = ?, explanation = ?, question_type = ?,
                            figure_text = ?, figure_page = ?, figure_caption = ?,
                            figure_number = ?
                        WHERE id = ?
                        """,
                        values + (existing[index]["id"],),
                    )
                else:
                    connection.execute(
                        """
                        INSERT INTO questions
                            (subject, module_number, topic, difficulty, question,
                             option1, option2, option3, option4, correct_answer,
                             explanation, from_pdf, teacher_id, approved,
                             pdf_note_id, question_type, figure_text, figure_page,
                             figure_caption, figure_number)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 1, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            pdf["subject"],
                            pdf["module_number"],
                        ) + values[:9] + (
                            pdf["teacher_id"],
                            published,
                            pdf["id"],
                        ) + values[9:],
                    )
            if len(existing) > len(drafts):
                connection.executemany(
                    "DELETE FROM questions WHERE id = ?",
                    [(row["id"],) for row in existing[len(drafts):]],
                )
            connection.commit()
        connection.execute(
            """
            INSERT OR REPLACE INTO app_metadata (key, value)
            VALUES ('pdf_question_generation_version', '13')
            """
        )
        connection.commit()
    except sqlite3.Error:
        connection.rollback()
        raise
    finally:
        connection.close()


def extract_pdf_text(pdf_path):
    reader = PdfReader(str(pdf_path), strict=False)
    if reader.is_encrypted and not reader.decrypt(""):
        return ""
    page_texts = [page.extract_text() or "" for page in reader.pages]
    extracted = "\n\f\n".join(page_texts).strip()
    return extracted + "\f" if extracted else ""


def extract_pdf_figures(pdf_path, subject, module_number, output_directory=None):
    figure_pattern = re.compile(
        r"\b(?:Figure|Fig\.?)\s*:?\s*(?:(?:Figure|Fig\.?)\s*)?"
        r"(\d+(?:\.\d+)?)\b(?:\s*[:\-–]\s*([^\r\n]+))?",
        re.IGNORECASE,
    )
    filename_subject = re.sub(r"[^a-z0-9]+", "_", subject.casefold()).strip("_")
    output_directory = Path(output_directory or (Path(app.static_folder) / "figures"))
    output_directory.mkdir(parents=True, exist_ok=True)
    document = fitz.open(str(pdf_path))
    extracted_figures = []
    seen_numbers = set()

    def page_images(page):
        image_placements = []
        for image in page.get_images(full=True):
            xref = image[0]
            rects = page.get_image_rects(xref)
            if rects:
                image_placements.extend((xref, rect) for rect in rects)
            else:
                image_placements.append((xref, None))
        return image_placements

    def image_bytes(document_handle, xref):
        pixmap = fitz.Pixmap(document_handle, xref)
        if pixmap.colorspace and pixmap.colorspace.n > 3:
            pixmap = fitz.Pixmap(fitz.csRGB, pixmap)
        return pixmap.tobytes("png")

    try:
        pages = [document[index] for index in range(document.page_count)]
        image_placements = [page_images(page) for page in pages]
        for page_index, page in enumerate(pages):
            captions = []
            for block in page.get_text("dict").get("blocks", []):
                if block.get("type") != 0:
                    continue
                for line in block.get("lines", []):
                    line_text = " ".join(
                        span.get("text", "") for span in line.get("spans", [])
                    ).strip()
                    for match in figure_pattern.finditer(line_text):
                        figure_number = match.group(1)
                        if figure_number in seen_numbers:
                            continue
                        caption_detail = re.sub(
                            r"\s+", " ", match.group(2) or ""
                        ).strip(" .:-–")
                        caption_detail = re.split(
                            r"\b(?:Figure|Fig\.?)\s*:?\s*"
                            r"(?:(?:Figure|Fig\.?)\s*)?\d+(?:\.\d+)?\b",
                            caption_detail,
                            maxsplit=1,
                            flags=re.IGNORECASE,
                        )[0].strip(" .:-–")
                        caption = caption_detail or "Figure {}".format(figure_number)
                        captions.append(
                            (figure_number, caption, fitz.Rect(line["bbox"]))
                        )

            for caption_index, (figure_number, caption, caption_rect) in enumerate(captions):
                same_page_images = image_placements[page_index]
                selected_image = None
                if same_page_images:
                    positioned_images = [
                        (xref, rect)
                        for xref, rect in same_page_images
                        if rect is not None
                    ]
                    if positioned_images:
                        selected_image = min(
                            positioned_images,
                            key=lambda item: abs(item[1].y1 - caption_rect.y0),
                        )[0]
                    else:
                        selected_image = same_page_images[
                            min(caption_index, len(same_page_images) - 1)
                        ][0]
                    png_bytes = image_bytes(document, selected_image)
                elif page_index + 1 < len(pages) and image_placements[page_index + 1]:
                    selected_image = image_placements[page_index + 1][0][0]
                    png_bytes = image_bytes(document, selected_image)
                else:
                    page_height = page.rect.height
                    clip = fitz.Rect(
                        page.rect.x0,
                        max(page.rect.y0, caption_rect.y0 - page_height * 0.48),
                        page.rect.x1,
                        min(page.rect.y1, caption_rect.y1 + page_height * 0.08),
                    )
                    pixmap = page.get_pixmap(
                        matrix=fitz.Matrix(1.5, 1.5),
                        clip=clip,
                        alpha=False,
                    )
                    png_bytes = pixmap.tobytes("png")

                number_slug = figure_number.replace(".", "_")
                filename = "{}_module{}_figure_{}.png".format(
                    filename_subject, module_number, number_slug
                )
                (output_directory / filename).write_bytes(png_bytes)
                extracted_figures.append(
                    {
                        "figure_number": figure_number,
                        "figure_caption": caption,
                        "image_path": Path("figures", filename).as_posix(),
                        "page_number": page_index + 1,
                    }
                )
                seen_numbers.add(figure_number)
    finally:
        document.close()
    return extracted_figures


def save_pdf_figures(pdf_note_id, subject, module_number, figures):
    if not figures:
        return
    connection = get_connection()
    try:
        connection.executemany(
            """
            INSERT INTO pdf_figures
                (pdf_note_id, subject, module_number, figure_number,
                 figure_caption, image_path, page_number)
            VALUES (?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(pdf_note_id, figure_number) DO UPDATE SET
                subject = excluded.subject,
                module_number = excluded.module_number,
                figure_caption = excluded.figure_caption,
                image_path = excluded.image_path,
                page_number = excluded.page_number
            """,
            [
                (
                    pdf_note_id,
                    subject,
                    module_number,
                    figure["figure_number"],
                    figure["figure_caption"],
                    figure["image_path"],
                    figure["page_number"],
                )
                for figure in figures
            ],
        )
        connection.commit()
    except sqlite3.Error:
        connection.rollback()
        raise
    finally:
        connection.close()


def backfill_existing_pdf_figures():
    connection = get_connection()
    try:
        version = connection.execute(
            "SELECT value FROM app_metadata WHERE key = 'pdf_figure_extraction_version'"
        ).fetchone()
        if version and version["value"] == "1":
            return
        pdfs = connection.execute(
            """
            SELECT id, subject, module_number, pdf_filename
            FROM pdf_notes ORDER BY id
            """
        ).fetchall()
    finally:
        connection.close()

    upload_folder = Path(app.config["UPLOAD_FOLDER"])
    for pdf in pdfs:
        pdf_path = upload_folder / pdf["pdf_filename"]
        if not pdf_path.is_file():
            app.logger.warning("Skipping figure extraction; uploaded PDF is missing: %s", pdf_path)
            continue
        try:
            figures = extract_pdf_figures(
                pdf_path, pdf["subject"], pdf["module_number"]
            )
        except (fitz.FileDataError, OSError, RuntimeError, ValueError) as error:
            app.logger.warning(
                "Could not extract figures from uploaded PDF %s: %s",
                pdf_path,
                error,
            )
            continue
        save_pdf_figures(
            pdf["id"], pdf["subject"], pdf["module_number"], figures
        )

    connection = get_connection()
    try:
        connection.execute(
            """
            INSERT OR REPLACE INTO app_metadata (key, value)
            VALUES ('pdf_figure_extraction_version', '1')
            """
        )
        connection.commit()
    finally:
        connection.close()


def valid_figure_image_path(image_path):
    if not image_path:
        return None
    relative_path = Path(image_path)
    if relative_path.is_absolute() or ".." in relative_path.parts:
        return None
    if not relative_path.parts or relative_path.parts[0] != "figures":
        return None
    if not (Path(app.static_folder) / relative_path).is_file():
        return None
    return relative_path.as_posix()


def question_figure_image_path(connection, question):
    if not question["figure_number"]:
        return None
    if question["pdf_note_id"]:
        figure = connection.execute(
            """
            SELECT image_path FROM pdf_figures
            WHERE pdf_note_id = ? AND figure_number = ?
            ORDER BY id DESC LIMIT 1
            """,
            (question["pdf_note_id"], question["figure_number"]),
        ).fetchone()
    else:
        figure = connection.execute(
            """
            SELECT image_path FROM pdf_figures
            WHERE subject = ? AND module_number = ? AND figure_number = ?
            ORDER BY id DESC LIMIT 1
            """,
            (
                question["subject"],
                question["module_number"],
                question["figure_number"],
            ),
        ).fetchone()
    return valid_figure_image_path(figure["image_path"]) if figure else None


def question_form_data(form):
    data = {
        "module_number": form.get("module_number", "").strip(),
        "topic": form.get("topic", "").strip(),
        "difficulty": form.get("difficulty", "").strip(),
        "question": form.get("question", "").strip(),
        "option1": form.get("option1", "").strip(),
        "option2": form.get("option2", "").strip(),
        "option3": form.get("option3", "").strip(),
        "option4": form.get("option4", "").strip(),
        "correct_answer": form.get("correct_answer", "").strip(),
        "explanation": form.get("explanation", "").strip(),
        "question_type": form.get("question_type", "theory").strip() or "theory",
    }
    return data


def validate_question_data(data, subject=None):
    try:
        module_number = int(data["module_number"])
    except ValueError:
        return None
    if module_number not in range(1, 6):
        return None
    if data["difficulty"] not in DIFFICULTIES:
        return None
    available_question_types = {"theory", "scenario"}
    if subject in CODE_SUBJECTS:
        available_question_types.update(("code", "diagram"))
    if data["question_type"] not in available_question_types:
        return None
    if data["correct_answer"] not in ("option1", "option2", "option3", "option4"):
        return None
    required_fields = (
        "topic", "question", "option1", "option2", "option3", "option4", "explanation"
    )
    if any(not data[field] for field in required_fields):
        return None
    if re.search(
        r"_{3,}|fill[\s-]+in[\s-]+the[\s-]+blank|completes this statement",
        data["question"],
        re.IGNORECASE,
    ):
        return None
    if len({data["option{}".format(index)].casefold() for index in range(1, 5)}) != 4:
        return None
    data["module_number"] = module_number
    return data


@login_manager.user_loader
def load_user(user_id):
    try:
        numeric_id = int(user_id)
    except (TypeError, ValueError):
        return None

    connection = get_connection()
    try:
        row = connection.execute(
            "SELECT id, name, email, role FROM users WHERE id = ?",
            (numeric_id,),
        ).fetchone()
        return User(row) if row else None
    finally:
        connection.close()


def teacher_required(view):
    @wraps(view)
    @login_required
    def wrapped_view(*args, **kwargs):
        if current_user.role != "teacher":
            return render_template("home.html", access_denied=True), 403
        return view(*args, **kwargs)

    return wrapped_view


@app.route("/")
def index():
    if current_user.is_authenticated:
        return redirect(url_for("home"))
    return render_template("index.html")


@app.route("/register", methods=["GET", "POST"])
def register():
    selected_role = request.args.get("role", "")
    if request.method == "POST":
        name = request.form.get("name", "").strip()
        email = request.form.get("email", "").strip().lower()
        password = request.form.get("password", "")
        role = request.form.get("role", "").strip().lower()
        selected_role = role
        usn = request.form.get("usn", "").strip() or None
        staff_id = request.form.get("staff_id", "").strip() or None
        branch = request.form.get("branch", "").strip() or None
        semester_value = request.form.get("semester", "").strip()
        subject_handling = request.form.get("subject_handling", "").strip() or None

        if not name or not email or not password:
            flash("Name, email, and password are required.", "error")
            return render_template(
                "register.html", subjects=SUBJECTS, selected_role=selected_role
            )

        if role == "student":
            if not usn or not branch or not semester_value:
                flash("USN, branch, and semester are required for students.", "error")
                return render_template(
                    "register.html", subjects=SUBJECTS, selected_role=selected_role
                )
            try:
                semester = int(semester_value)
                if semester < 1:
                    raise ValueError
            except ValueError:
                flash("Semester must be a positive whole number.", "error")
                return render_template(
                    "register.html", subjects=SUBJECTS, selected_role=selected_role
                )
            staff_id = None
            subject_handling = None
        elif role == "teacher":
            if not staff_id or subject_handling not in SUBJECTS:
                flash("Staff ID and a valid subject are required for teachers.", "error")
                return render_template(
                    "register.html", subjects=SUBJECTS, selected_role=selected_role
                )
            usn = None
            branch = None
            semester = None
        else:
            flash("Choose Student or Teacher.", "error")
            return render_template(
                "register.html", subjects=SUBJECTS, selected_role=selected_role
            )

        connection = get_connection()
        try:
            connection.execute(
                """
                INSERT INTO users
                    (name, usn, staff_id, email, password_hash, role,
                     branch, semester, subject_handling)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    name,
                    usn,
                    staff_id,
                    email,
                    generate_password_hash(password),
                    role,
                    branch,
                    semester,
                    subject_handling,
                ),
            )
            connection.commit()
        except sqlite3.IntegrityError:
            connection.rollback()
            flash("An account with that email, USN, or Staff ID already exists.", "error")
            if selected_role not in ("student", "teacher"):
                selected_role = ""
            return render_template(
                "register.html", subjects=SUBJECTS, selected_role=selected_role
            )
        finally:
            connection.close()

        flash("Registration successful. Please log in.", "success")
        return redirect(url_for("login"))

    if selected_role not in ("student", "teacher"):
        selected_role = ""
    return render_template(
        "register.html", subjects=SUBJECTS, selected_role=selected_role
    )


@app.route("/login", defaults={"role": None}, methods=["GET", "POST"])
@app.route("/login/<role>", methods=["GET", "POST"])
def login(role=None):
    if current_user.is_authenticated:
        return redirect(url_for("home"))

    if role not in (None, "student", "teacher"):
        abort(404)
    selected_role = role
    if request.method == "POST":
        email = request.form.get("email", "").strip().lower()
        password = request.form.get("password", "")
        submitted_role = request.form.get("role", "").strip().lower()
        if selected_role is None:
            selected_role = submitted_role

        connection = get_connection()
        try:
            row = connection.execute(
                "SELECT * FROM users WHERE email = ?", (email,)
            ).fetchone()
        finally:
            connection.close()

        if (
            row
            and selected_role == row["role"]
            and check_password_hash(row["password_hash"], password)
        ):
            login_user(User(row))
            return redirect(
                url_for(
                    "teacher_dashboard"
                    if row["role"] == "teacher"
                    else "student_dashboard"
                )
            )

        flash("Invalid email, password, or account type.", "error")

    return render_template("login.html", selected_role=selected_role)


@app.route("/home")
@login_required
def home():
    return redirect(
        url_for(
            "teacher_dashboard"
            if current_user.role == "teacher"
            else "student_dashboard"
        )
    )


@app.route("/student/dashboard")
@login_required
def student_dashboard():
    if current_user.role != "student":
        return render_template("home.html", access_denied=True), 403

    connection = get_connection()
    try:
        student = connection.execute(
            "SELECT name, email, usn, branch, semester FROM users WHERE id = ?",
            (current_user.id,),
        ).fetchone()
        attempts = connection.execute(
            """
            SELECT id, subject, module_number, score, total, date
            FROM quiz_attempts
            WHERE student_id = ?
            ORDER BY date DESC, id DESC
            """,
            (current_user.id,),
        ).fetchall()
        points_row = connection.execute(
            "SELECT total FROM points WHERE user_id = ?",
            (current_user.id,),
        ).fetchone()
        topic_rows = connection.execute(
            """
            SELECT COALESCE(NULLIF(topic, ''), 'Uncategorized') AS topic,
                   SUM(is_correct) AS correct_count, COUNT(*) AS total_count
            FROM student_answers
            WHERE student_id = ?
            GROUP BY COALESCE(NULLIF(topic, ''), 'Uncategorized')
            HAVING COUNT(*) >= 2
            ORDER BY SUM(is_correct) * 1.0 / COUNT(*), COUNT(*) DESC
            """,
            (current_user.id,),
        ).fetchall()
        certificate_progress = {
            subject_name: load_subject_certificate_progress(
                connection, current_user.id, subject_name
            )
            for subject_name in SUBJECTS
        }
    finally:
        connection.close()

    completed_attempts = [attempt for attempt in attempts if attempt["total"] > 0]
    average_score = (
        sum(100.0 * attempt["score"] / attempt["total"] for attempt in completed_attempts)
        / len(completed_attempts)
        if completed_attempts
        else None
    )
    learning_level = (
        "Beginner"
        if average_score is None or average_score < 50
        else "Intermediate"
        if average_score < 80
        else "Advanced"
    )
    progress_by_subject = {}
    for subject_name in SUBJECTS:
        subject_attempts = [
            attempt
            for attempt in completed_attempts
            if attempt["subject"] == subject_name
        ]
        completed_modules = {
            attempt["module_number"] for attempt in subject_attempts
        }
        progress_by_subject[subject_name] = {
            "completed_modules": len(completed_modules),
            "progress": round(100 * len(completed_modules) / 5),
            "average_score": (
                round(
                    sum(
                        100.0 * attempt["score"] / attempt["total"]
                        for attempt in subject_attempts
                    )
                    / len(subject_attempts)
                )
                if subject_attempts
                else None
            ),
            "quiz_count": len(subject_attempts),
        }

    topics = []
    for row in topic_rows:
        accuracy = 100.0 * row["correct_count"] / row["total_count"]
        topics.append(
            {
                "topic": row["topic"],
                "accuracy": round(accuracy),
                "total": row["total_count"],
                "category": "strong" if accuracy >= 80 else "weak" if accuracy < 60 else "steady",
            }
        )
    strong_topics = [topic for topic in topics if topic["category"] == "strong"][:3]
    weak_topics = [topic for topic in topics if topic["category"] == "weak"][:3]

    recent_attempts = []
    for attempt in attempts[:5]:
        recent_attempts.append(
            {
                "id": attempt["id"],
                "subject": attempt["subject"],
                "module_number": attempt["module_number"],
                "date": attempt["date"],
                "completed": attempt["total"] > 0,
                "score_percent": (
                    round(100.0 * attempt["score"] / attempt["total"])
                    if attempt["total"]
                    else None
                ),
                "score": attempt["score"],
                "total": attempt["total"],
            }
        )
    chart_attempts = list(reversed(completed_attempts[:10]))

    return render_template(
        "student_dashboard.html",
        student=student,
        total_quizzes=len(attempts),
        average_score=round(average_score, 1) if average_score is not None else None,
        total_points=points_row["total"] if points_row else 0,
        learning_level=learning_level,
        progress_by_subject=progress_by_subject,
        weak_topics=weak_topics,
        strong_topics=strong_topics,
        recent_attempts=recent_attempts,
        chart_labels=[attempt["date"][:10] for attempt in chart_attempts],
        chart_scores=[
            round(100.0 * attempt["score"] / attempt["total"], 1)
            for attempt in chart_attempts
        ],
        certificate_progress=certificate_progress,
        subjects=SUBJECTS,
    )


def password_reset_serializer():
    return URLSafeTimedSerializer(app.config["SECRET_KEY"])


def send_password_reset_email(email, reset_url):
    if not app.config["MAIL_SERVER"] or not app.config["MAIL_FROM"]:
        raise RuntimeError("Password reset email delivery is not configured.")
    message = EmailMessage()
    message["Subject"] = "Reset your Quiz Adaptive password"
    message["From"] = app.config["MAIL_FROM"]
    message["To"] = email
    message.set_content(
        "Use this link within one hour to reset your Quiz Adaptive password:\n\n"
        + reset_url
    )
    with smtplib.SMTP(
        app.config["MAIL_SERVER"],
        app.config["MAIL_PORT"],
        timeout=15,
    ) as mail_server:
        mail_server.starttls()
        if app.config["MAIL_USERNAME"]:
            mail_server.login(
                app.config["MAIL_USERNAME"],
                app.config["MAIL_PASSWORD"] or "",
            )
        mail_server.send_message(message)


@app.route("/forgot-password", methods=["GET", "POST"])
def forgot_password():
    if request.method == "POST":
        email = request.form.get("email", "").strip().lower()
        if not app.config["MAIL_SERVER"] or not app.config["MAIL_FROM"]:
            flash(
                "Password recovery is not available until email delivery is configured.",
                "error",
            )
            return render_template("forgot_password.html")

        connection = get_connection()
        try:
            user = connection.execute(
                "SELECT id FROM users WHERE email = ?",
                (email,),
            ).fetchone()
        finally:
            connection.close()

        if user:
            token = password_reset_serializer().dumps(
                {"user_id": user["id"]},
                salt="quiz-adaptive-password-reset",
            )
            reset_url = url_for(
                "reset_password",
                token=token,
                _external=True,
            )
            try:
                send_password_reset_email(email, reset_url)
            except (OSError, smtplib.SMTPException):
                app.logger.exception("Password reset email delivery failed.")
                flash("Unable to send a password reset email right now.", "error")
                return render_template("forgot_password.html"), 503

        flash(
            "If an account exists for that email, a password reset link has been sent.",
            "success",
        )
        return redirect(url_for("login"))

    return render_template("forgot_password.html")


@app.route("/reset-password/<token>", methods=["GET", "POST"])
def reset_password(token):
    try:
        data = password_reset_serializer().loads(
            token,
            salt="quiz-adaptive-password-reset",
            max_age=3600,
        )
    except (BadSignature, SignatureExpired):
        flash("This password reset link is invalid or has expired.", "error")
        return redirect(url_for("forgot_password"))

    if request.method == "POST":
        password = request.form.get("password", "")
        if len(password) < 8:
            flash("Use a password with at least 8 characters.", "error")
            return render_template("reset_password.html", token=token)
        connection = get_connection()
        try:
            cursor = connection.execute(
                "UPDATE users SET password_hash = ? WHERE id = ?",
                (generate_password_hash(password), data["user_id"]),
            )
            if cursor.rowcount == 0:
                abort(404)
            connection.commit()
        except sqlite3.Error:
            connection.rollback()
            raise
        finally:
            connection.close()
        flash("Your password has been reset. Please sign in.", "success")
        return redirect(url_for("login"))

    return render_template("reset_password.html", token=token)


@app.route("/teacher-dashboard")
@teacher_required
def teacher_dashboard():
    subject = current_user_subject()
    connection = get_connection()
    try:
        metrics = {
            "students": connection.execute(
                "SELECT COUNT(*) FROM users WHERE role = 'student'"
            ).fetchone()[0],
            "quizzes": connection.execute(
                "SELECT COUNT(*) FROM quiz_attempts WHERE subject = ? AND total > 0",
                (subject,),
            ).fetchone()[0],
            "average": connection.execute(
                """
                SELECT AVG(CASE WHEN total > 0
                                THEN score * 100.0 / total
                                ELSE score END)
                FROM quiz_attempts WHERE subject = ? AND total > 0
                """,
                (subject,),
            ).fetchone()[0],
        }
        module_performance = connection.execute(
            """
            SELECT module_number,
                   AVG(score * 100.0 / total) AS average_score
            FROM quiz_attempts
            WHERE subject = ? AND total > 0
            GROUP BY module_number
            ORDER BY module_number
            """,
            (subject,),
        ).fetchall()
        module_cards = []
        for module_number in range(1, 6):
            pdf_count = connection.execute(
                """
                SELECT COUNT(*) FROM pdf_notes
                WHERE teacher_id = ? AND subject = ? AND module_number = ?
                """,
                (current_user.id, subject, module_number),
            ).fetchone()[0]
            question_counts = connection.execute(
                """
                SELECT COUNT(DISTINCT question) AS generated,
                       COUNT(DISTINCT CASE WHEN approved = 1 THEN question END)
                           AS approved
                FROM questions
                WHERE teacher_id = ? AND subject = ? AND module_number = ?
                  AND from_pdf = 1
                """,
                (current_user.id, subject, module_number),
            ).fetchone()
            module_status = connection.execute(
                """
                SELECT COUNT(*) AS total,
                       COALESCE(SUM(approved), 0) AS approved
                FROM questions
                WHERE subject = ? AND module_number = ?
                """,
                (subject, module_number),
            ).fetchone()
            module_cards.append(
                {
                    "module_number": module_number,
                    "pdf_uploaded": pdf_count > 0,
                    "generated": question_counts["generated"],
                    "approved": question_counts["approved"],
                    "published": (
                        module_status["total"] > 0
                        and module_status["approved"] == module_status["total"]
                    ),
                }
            )
        students = connection.execute(
            """
            SELECT u.id, u.name, u.usn,
                   (SELECT COUNT(*) FROM quiz_attempts
                    WHERE student_id = u.id AND subject = ? AND total > 0) AS total_quizzes,
                   (SELECT AVG(CASE WHEN total > 0
                                    THEN score * 100.0 / total
                                    ELSE score END)
                    FROM quiz_attempts
                    WHERE student_id = u.id AND subject = ? AND total > 0) AS average_score,
                   (SELECT id FROM quiz_attempts
                    WHERE student_id = u.id AND subject = ?
                    ORDER BY date DESC, id DESC LIMIT 1) AS latest_attempt_id,
                   (SELECT CASE WHEN total > 0 THEN 'completed' ELSE 'incomplete' END
                    FROM quiz_attempts
                    WHERE student_id = u.id AND subject = ?
                    ORDER BY date DESC, id DESC LIMIT 1) AS latest_attempt_status
            FROM users u
            WHERE u.role = 'student'
            ORDER BY u.name COLLATE NOCASE
            """,
            (subject, subject, subject, subject),
        ).fetchall()
        eligible_certificate_student_ids = {
            student["id"]
            for student in students
            if load_subject_certificate_progress(
                connection, student["id"], subject
            )["eligible"]
        }
        progress_by_student = load_progress_modules(connection, subject)
    finally:
        connection.close()
    return render_template(
        "teacher_dashboard.html",
        subject=subject,
        metrics=metrics,
        module_chart_labels=[
            "Module {}".format(row["module_number"])
            for row in module_performance
        ],
        module_chart_scores=[
            round(row["average_score"], 1) for row in module_performance
        ],
        students=students,
        eligible_certificate_student_ids=eligible_certificate_student_ids,
        progress_by_student=progress_by_student,
        module_cards=module_cards,
    )


def current_user_subject():
    connection = get_connection()
    try:
        row = connection.execute(
            "SELECT subject_handling FROM users WHERE id = ? AND role = 'teacher'",
            (current_user.id,),
        ).fetchone()
        if not row or row["subject_handling"] not in SUBJECTS:
            abort(403)
        return row["subject_handling"]
    finally:
        connection.close()


@app.route("/teacher/modules/<int:module_number>/questions")
@teacher_required
def teacher_module_questions(module_number):
    if module_number not in range(1, 6):
        abort(404)
    subject = current_user_subject()
    connection = get_connection()
    try:
        pdfs = connection.execute(
            """
            SELECT id, pdf_filename, upload_date FROM pdf_notes
            WHERE teacher_id = ? AND subject = ? AND module_number = ?
            ORDER BY upload_date DESC
            """,
            (current_user.id, subject, module_number),
        ).fetchall()
        figure_rows = connection.execute(
            """
            SELECT DISTINCT question.figure_number, question.figure_caption,
                   question.figure_text, figure.image_path
            FROM questions AS question
            LEFT JOIN pdf_figures AS figure
              ON figure.pdf_note_id = question.pdf_note_id
             AND figure.figure_number = question.figure_number
            WHERE question.teacher_id = ? AND question.subject = ?
              AND question.module_number = ? AND question.from_pdf = 1
              AND question.figure_number IS NOT NULL
            ORDER BY question.figure_number
            """,
            (current_user.id, subject, module_number),
        ).fetchall()
        figure_previews = []
        for row in figure_rows:
            figure = dict(row)
            figure["image_path"] = valid_figure_image_path(figure["image_path"])
            figure_previews.append(figure)
    finally:
        connection.close()
    return render_template(
        "teacher_module_questions.html",
        subject=subject,
        module_number=module_number,
        pdfs=pdfs,
        figure_previews=figure_previews,
    )


@app.route("/teacher/notes/<int:note_id>")
@teacher_required
def teacher_pdf(note_id):
    subject = current_user_subject()
    connection = get_connection()
    try:
        note = connection.execute(
            """
            SELECT pdf_filename FROM pdf_notes
            WHERE id = ? AND teacher_id = ? AND subject = ?
            """,
            (note_id, current_user.id, subject),
        ).fetchone()
    finally:
        connection.close()
    if not note:
        abort(404)
    return send_from_directory(
        app.config["UPLOAD_FOLDER"],
        note["pdf_filename"],
        as_attachment=request.args.get("download") == "1",
        mimetype="application/pdf",
    )


def question_form_response(subject, question=None, form_data=None, is_edit=False, status=200):
    return render_template(
        "add_question.html",
        subject=subject,
        question=question,
        form_data=form_data or (dict(question) if question else {}),
        is_edit=is_edit,
        modules=range(1, 6),
        difficulties=DIFFICULTIES,
        question_types=(
            ("theory", "scenario", "code", "diagram")
            if subject in CODE_SUBJECTS
            else ("theory", "scenario")
        ),
    ), status


@app.route("/teacher/questions/<int:question_id>/edit", methods=["GET", "POST"])
@teacher_required
def edit_question(question_id):
    subject = current_user_subject()
    connection = get_connection()
    try:
        question = connection.execute(
            """
            SELECT * FROM questions
            WHERE id = ? AND teacher_id = ? AND subject = ?
            """,
            (question_id, current_user.id, subject),
        ).fetchone()
    finally:
        connection.close()
    if not question:
        abort(404)
    if request.method == "POST":
        data = question_form_data(request.form)
        if not validate_question_data(data, subject):
            flash(
                "Enter a valid module, topic, difficulty, question, four unique options, correct option, and explanation.",
                "error",
            )
            return question_form_response(
                subject, question=question, form_data=data, is_edit=True, status=400
            )
        connection = get_connection()
        try:
            connection.execute(
                """
                UPDATE questions
                SET module_number = ?, topic = ?, difficulty = ?, question = ?,
                    option1 = ?, option2 = ?, option3 = ?, option4 = ?,
                    correct_answer = ?, explanation = ?, question_type = ?
                WHERE id = ? AND teacher_id = ? AND subject = ?
                """,
                (
                    data["module_number"],
                    data["topic"],
                    data["difficulty"],
                    data["question"],
                    data["option1"],
                    data["option2"],
                    data["option3"],
                    data["option4"],
                    data["correct_answer"],
                    data["explanation"],
                    data["question_type"],
                    question_id,
                    current_user.id,
                    subject,
                ),
            )
            connection.commit()
        finally:
            connection.close()
        flash("Question updated.", "success")
        return redirect(url_for("teacher_dashboard"))
    return question_form_response(subject, question=question, is_edit=True)


@app.route("/teacher/questions/<int:question_id>/delete", methods=["POST"])
@teacher_required
def delete_question(question_id):
    subject = current_user_subject()
    connection = get_connection()
    try:
        cursor = connection.execute(
            "DELETE FROM questions WHERE id = ? AND teacher_id = ? AND subject = ?",
            (question_id, current_user.id, subject),
        )
        if cursor.rowcount != 1:
            abort(404)
        connection.commit()
    finally:
        connection.close()
    flash("Question deleted.", "success")
    return redirect(url_for("teacher_dashboard"))


@app.route("/teacher/upload", methods=["GET", "POST"])
@teacher_required
def upload_pdf():
    subject = current_user_subject()
    if request.method == "POST":
        auto_publish = request.form.get("auto_publish") == "1"
        module_value = request.form.get("module_number", "")
        try:
            module_number = int(module_value)
        except ValueError:
            module_number = 0
        uploaded_file = request.files.get("pdf_file")

        if module_number not in range(1, 6):
            flash("Choose a module from 1 to 5.", "error")
            return render_template("upload_pdf.html", subject=subject)
        if not uploaded_file or not uploaded_file.filename:
            flash("Choose a PDF file to upload.", "error")
            return render_template("upload_pdf.html", subject=subject)
        filename = secure_filename(uploaded_file.filename)
        if not filename.lower().endswith(".pdf"):
            flash("Only PDF files are allowed.", "error")
            return render_template("upload_pdf.html", subject=subject)
        if uploaded_file.stream.read(5) != b"%PDF-":
            flash("The selected file is not a valid PDF.", "error")
            return render_template("upload_pdf.html", subject=subject)
        uploaded_file.stream.seek(0)

        stored_filename = "{}_{}".format(uuid.uuid4().hex, filename)
        upload_folder = Path(app.config["UPLOAD_FOLDER"])
        upload_folder.mkdir(parents=True, exist_ok=True)
        uploaded_file.save(upload_folder / stored_filename)
        try:
            extracted_text = extract_pdf_text(upload_folder / stored_filename)
        except (PdfReadError, OSError, ValueError):
            extracted_text = ""
        figure_extraction_failed = False
        try:
            extracted_figures = extract_pdf_figures(
                upload_folder / stored_filename, subject, module_number
            )
        except (fitz.FileDataError, OSError, RuntimeError, ValueError) as error:
            app.logger.warning(
                "Could not extract figure images from uploaded PDF %s: %s",
                stored_filename,
                error,
            )
            extracted_figures = []
            figure_extraction_failed = True
        print("PDF Text Length: {} characters".format(len(extracted_text)))
        print("PDF Text Preview (first 500 characters):")
        print(extracted_text[:500])

        connection = get_connection()
        try:
            cursor = connection.execute(
                """
                INSERT INTO pdf_notes
                    (teacher_id, subject, module_number, pdf_filename, extracted_text)
                VALUES (?, ?, ?, ?, ?)
                """,
                (
                    current_user.id,
                    subject,
                    module_number,
                    stored_filename,
                    extracted_text,
                ),
            )
            connection.commit()
            pdf_id = cursor.lastrowid
        except sqlite3.Error:
            connection.rollback()
            try:
                (upload_folder / stored_filename).unlink()
            except FileNotFoundError:
                pass
            raise
        finally:
            connection.close()
        save_pdf_figures(
            pdf_id, subject, module_number, extracted_figures
        )
        if figure_extraction_failed:
            flash(
                "PDF text was saved, but figure images could not be extracted.",
                "warning",
            )
        if not extracted_text.strip():
            flash(
                "PDF text not readable, please upload text-based PDF",
                "error",
            )
            return redirect(
                url_for("teacher_module_questions", module_number=module_number)
            )
        drafts = generate_pdf_question_drafts(extracted_text, subject)
        inserted_count = 0
        if drafts:
            connection = get_connection()
            try:
                existing_questions = connection.execute(
                    """
                    SELECT question FROM questions
                    WHERE subject = ? AND module_number = ?
                    """,
                    (subject, module_number),
                ).fetchall()
                existing_question_keys = {
                    re.sub(r"\s+", " ", row["question"]).strip().casefold()
                    for row in existing_questions
                }
                for draft in drafts:
                    question_key = re.sub(
                        r"\s+", " ", draft["question"]
                    ).strip().casefold()
                    if question_key in existing_question_keys:
                        continue
                    connection.execute(
                        """
                        INSERT INTO questions
                            (subject, module_number, topic, difficulty, question,
                             option1, option2, option3, option4, correct_answer,
                             explanation, from_pdf, teacher_id, approved,
                             pdf_note_id, question_type, figure_text, figure_page,
                             figure_caption, figure_number)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 1, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            subject,
                            module_number,
                            draft["topic"],
                            draft["difficulty"],
                            draft["question"],
                            draft["option1"],
                            draft["option2"],
                            draft["option3"],
                            draft["option4"],
                            draft["correct_answer"],
                            draft["explanation"],
                            current_user.id,
                            int(auto_publish),
                            pdf_id,
                            draft["question_type"],
                            draft.get("figure_text"),
                            draft.get("figure_page"),
                            draft.get("figure_caption"),
                            draft.get("figure_number"),
                        ),
                    )
                    existing_question_keys.add(question_key)
                    inserted_count += 1
                connection.commit()
            except sqlite3.Error:
                connection.rollback()
                raise
            finally:
                connection.close()
        if auto_publish and inserted_count:
            flash(
                "PDF questions auto-published. Students can take the quiz.",
                "success",
            )
        elif inserted_count:
            flash(
                "PDF uploaded. {} unique question drafts await your review.".format(
                    inserted_count
                ),
                "success",
            )
        if len(drafts) < 10:
            flash(
                "PDF too short, upload bigger PDF. Generated {} unique question(s).".format(
                    inserted_count
                ),
                "warning",
            )
        elif not inserted_count:
            flash(
                "No new unique questions were generated; matching questions already exist for this subject and module.",
                "info",
            )
        return redirect(
            url_for("teacher_module_questions", module_number=module_number)
        )

    return render_template("upload_pdf.html", subject=subject)


@app.route("/review_questions/<int:pdf_id>")
@teacher_required
def review_questions(pdf_id):
    subject = current_user_subject()
    connection = get_connection()
    try:
        pdf = connection.execute(
            """
            SELECT id, module_number
            FROM pdf_notes
            WHERE id = ? AND teacher_id = ? AND subject = ?
            """,
            (pdf_id, current_user.id, subject),
        ).fetchone()
        if not pdf:
            abort(404)
    finally:
        connection.close()
    return redirect(
        url_for("teacher_module_questions", module_number=pdf["module_number"])
    )


@app.route("/teacher/modules/<int:module_number>/publish", methods=["POST"])
@teacher_required
def publish_module_questions(module_number):
    if module_number not in range(1, 6):
        abort(404)
    subject = current_user_subject()
    connection = get_connection()
    try:
        question_count = connection.execute(
            """
            SELECT COUNT(*) FROM questions
            WHERE subject = ? AND module_number = ?
            """,
            (subject, module_number),
        ).fetchone()[0]
        connection.execute(
            """
            UPDATE questions SET approved = 1
            WHERE subject = ? AND module_number = ?
            """,
            (subject, module_number),
        )
        connection.commit()
    finally:
        connection.close()
    if question_count:
        flash(
            "Module Published Successfully! Students can now take quiz.",
            "success",
        )
    else:
        flash("There are no questions to publish for this module yet.", "warning")
    return redirect(url_for("teacher_dashboard"))


@app.route("/teacher/notes/<int:note_id>/delete", methods=["POST"])
@teacher_required
def delete_pdf(note_id):
    subject = current_user_subject()
    connection = get_connection()
    try:
        note = connection.execute(
            """
            SELECT pdf_filename FROM pdf_notes
            WHERE id = ? AND teacher_id = ? AND subject = ?
            """,
            (note_id, current_user.id, subject),
        ).fetchone()
        if not note:
            abort(404)
        path = Path(app.config["UPLOAD_FOLDER"]) / note["pdf_filename"]
        try:
            path.unlink()
        except FileNotFoundError:
            pass
        connection.execute(
            "DELETE FROM questions WHERE pdf_note_id = ? AND teacher_id = ?",
            (note_id, current_user.id),
        )
        connection.execute("DELETE FROM pdf_notes WHERE id = ?", (note_id,))
        connection.commit()
    finally:
        connection.close()
    flash("PDF notes deleted.", "success")
    return redirect(url_for("teacher_dashboard"))


@app.route("/student/subjects")
@app.route("/student/subjects/<path:subject>")
@login_required
def student_subjects(subject=None):
    if current_user.role != "student":
        return render_template("home.html", access_denied=True), 403
    if subject is not None and subject not in SUBJECTS:
        abort(404)
    selected_subject = subject
    connection = get_connection()
    try:
        notes = connection.execute(
            """
            SELECT id, subject, module_number, pdf_filename, upload_date
            FROM pdf_notes
            ORDER BY subject, module_number, upload_date DESC
            """
        ).fetchall()
        completed_rows = connection.execute(
            """
            SELECT DISTINCT subject, module_number FROM quiz_attempts
            WHERE student_id = ? AND total > 0
            """,
            (current_user.id,),
        ).fetchall()
        approved_rows = connection.execute(
            """
            SELECT subject, module_number, COUNT(*) AS question_count
            FROM questions
            WHERE approved = 1
            GROUP BY subject, module_number
            """
        ).fetchall()
        certificate_progress = (
            load_subject_certificate_progress(
                connection, current_user.id, selected_subject
            )
            if selected_subject
            else None
        )
    finally:
        connection.close()
    notes_by_subject = {subject: {module: [] for module in range(1, 6)} for subject in SUBJECTS}
    for note in notes:
        notes_by_subject[note["subject"]][note["module_number"]].append(note)
    completed_modules = {
        (row["subject"], row["module_number"]) for row in completed_rows
    }
    approved_questions = {
        (row["subject"], row["module_number"]): row["question_count"]
        for row in approved_rows
    }
    module_states = {}
    for subject_name in SUBJECTS:
        module_states[subject_name] = {}
        completed_for_subject = {
            module for completed_subject, module in completed_modules
            if completed_subject == subject_name
        }
        for module_number in range(1, 6):
            module_notes = notes_by_subject[subject_name][module_number]
            has_pdf = bool(module_notes)
            missing_previous = next(
            (
                previous_module
                for previous_module in range(1, module_number)
                if previous_module not in completed_for_subject
            ),
            None,
            )
            module_states[subject_name][module_number] = {
            "has_pdf": has_pdf,
            "completed": module_number in completed_for_subject,
            "unlocked": has_pdf and missing_previous is None,
            "missing_previous": missing_previous,
            "question_count": approved_questions.get((subject_name, module_number), 0),
            }
    return render_template(
        "student_subjects.html",
        subjects=SUBJECTS,
        selected_subject=selected_subject,
        notes_by_subject=notes_by_subject,
        module_states=module_states,
        certificate_progress=certificate_progress,
    )


def load_subject_certificate_progress(connection, student_id, subject):
    modules = []
    exact_percentages = []
    for module_number in range(1, 6):
        attempt = connection.execute(
            """
            SELECT score, total, date FROM quiz_attempts
            WHERE student_id = ? AND subject = ? AND module_number = ? AND total > 0
            ORDER BY date DESC, id DESC LIMIT 1
            """,
            (student_id, subject, module_number),
        ).fetchone()
        exact_percentage = (
            100.0 * attempt["score"] / attempt["total"] if attempt else 0
        )
        exact_percentages.append(exact_percentage)
        percentage = (
            round(exact_percentage) if attempt else 0
        )
        modules.append(
            {
                "module_number": module_number,
                "percentage": percentage,
                "completed": attempt is not None,
                "date": attempt["date"] if attempt else None,
            }
        )
    overall_exact = sum(exact_percentages) / 5
    overall_percent = round(overall_exact)
    all_modules_complete = all(module["completed"] for module in modules)
    return {
        "modules": modules,
        "overall_percent": overall_percent,
        "all_modules_complete": all_modules_complete,
        "eligible": all_modules_complete and overall_exact > 80,
        "completion_date": max(
            (module["date"] for module in modules if module["date"]),
            default=None,
        ),
    }


@app.route("/student/certificate/<path:subject>")
@login_required
def student_certificate(subject):
    if current_user.role != "student":
        return render_template("home.html", access_denied=True), 403
    if subject not in SUBJECTS:
        abort(404)
    connection = get_connection()
    try:
        student = connection.execute(
            "SELECT name, usn FROM users WHERE id = ? AND role = 'student'",
            (current_user.id,),
        ).fetchone()
        if not student:
            abort(404)
        certificate_progress = load_subject_certificate_progress(
            connection, current_user.id, subject
        )
    finally:
        connection.close()
    if not certificate_progress["eligible"]:
        flash(
            "Complete all five modules and achieve more than 80% overall to qualify.",
            "warning",
        )
        return redirect(url_for("student_subjects", subject=subject))
    return render_template(
        "certificate.html",
        student=student,
        subject=subject,
        certificate_progress=certificate_progress,
        project_name="Quiz Adaptive",
        teacher_view=False,
    )


@app.route("/teacher/students/<int:student_id>/certificate/<path:subject>")
@teacher_required
def teacher_student_certificate(student_id, subject):
    if subject != current_user_subject() or subject not in SUBJECTS:
        abort(404)
    connection = get_connection()
    try:
        student = connection.execute(
            "SELECT name, usn FROM users WHERE id = ? AND role = 'student'",
            (student_id,),
        ).fetchone()
        if not student:
            abort(404)
        certificate_progress = load_subject_certificate_progress(
            connection, student_id, subject
        )
    finally:
        connection.close()
    if not certificate_progress["eligible"]:
        abort(404)
    return render_template(
        "certificate.html",
        student=student,
        subject=subject,
        certificate_progress=certificate_progress,
        project_name="Quiz Adaptive",
        teacher_view=True,
    )


@app.route("/student/notes/<int:note_id>")
@login_required
def student_pdf(note_id):
    if current_user.role != "student":
        return render_template("home.html", access_denied=True), 403
    connection = get_connection()
    try:
        note = connection.execute(
            "SELECT pdf_filename FROM pdf_notes WHERE id = ?", (note_id,)
        ).fetchone()
    finally:
        connection.close()
    if not note:
        abort(404)
    return send_from_directory(
        app.config["UPLOAD_FOLDER"],
        note["pdf_filename"],
        as_attachment=request.args.get("download") == "1",
        mimetype="application/pdf",
    )


def choose_next_question(connection, state, target_difficulty, preferred_topic=None):
    pool_ids = state.get("question_pool_ids", [])
    if not pool_ids:
        return None
    placeholders = ", ".join("?" for _ in pool_ids)
    rows = connection.execute(
        """
        SELECT * FROM questions
        WHERE subject = ? AND module_number = ? AND approved = 1
          AND id IN ({})
        """.format(placeholders),
        (state["subject"], state["module_number"], *pool_ids),
    ).fetchall()
    slot_mode = "asked_slots" in state
    if slot_mode:
        rows_by_id = {row["id"]: row for row in rows}
        asked_slots = set(state["asked_slots"])
        remaining = [
            (slot, rows_by_id[question_id])
            for slot, question_id in enumerate(pool_ids)
            if slot not in asked_slots and question_id in rows_by_id
        ]
    else:
        asked_ids = set(state["asked_ids"])
        remaining = [
            (None, row) for row in rows if row["id"] not in asked_ids
        ]
    if not remaining:
        return None

    candidates = remaining
    if preferred_topic:
        topic_questions = [
            item for item in candidates
            if item[1]["topic"].casefold() == preferred_topic.casefold()
            and item[1]["difficulty"] == "Easy"
        ]
        if topic_questions:
            candidates = topic_questions
    exact_match = [
        item for item in candidates
        if item[1]["difficulty"] == target_difficulty
    ]
    if exact_match:
        candidates = exact_match
    else:
        ranks = {"Easy": 0, "Medium": 1, "Hard": 2}
        target_rank = ranks[target_difficulty]
        nearest_rank = min(
            abs(ranks[item[1]["difficulty"]] - target_rank)
            for item in candidates
        )
        candidates = [
            item for item in candidates
            if abs(ranks[item[1]["difficulty"]] - target_rank) == nearest_rank
        ]

    selected_slot, selected = random.choice(candidates)
    if slot_mode:
        state["asked_slots"].append(selected_slot)
    state["asked_ids"].append(selected["id"])
    state["current_question_id"] = selected["id"]
    option_keys = ["option1", "option2", "option3", "option4"]
    random.shuffle(option_keys)
    state["option_order"] = option_keys
    state.setdefault("option_orders", {})[str(selected["id"])] = option_keys
    return selected


def save_quiz_attempt(state):
    connection = get_connection()
    try:
        attempt_id = state.get("attempt_id")
        if attempt_id:
            connection.execute(
                """
                UPDATE quiz_attempts
                SET score = ?, total = ?, date = CURRENT_TIMESTAMP
                WHERE id = ? AND student_id = ?
                """,
                (
                    state["correct_count"],
                    len(state["answers"]),
                    attempt_id,
                    state["student_id"],
                ),
            )
        else:
            cursor = connection.execute(
                """
                INSERT INTO quiz_attempts
                    (student_id, subject, module_number, score, total, date)
                VALUES (?, ?, ?, ?, ?, CURRENT_TIMESTAMP)
                """,
                (
                    state["student_id"],
                    state["subject"],
                    state["module_number"],
                    state["correct_count"],
                    len(state["answers"]),
                ),
            )
            attempt_id = cursor.lastrowid
        connection.executemany(
            """
            INSERT INTO quiz_responses
                (attempt_id, question_id, topic, selected_option, correct)
            VALUES (?, ?, ?, ?, ?)
            """,
            [
                (
                    attempt_id,
                    answer["question_id"],
                    answer["topic"],
                    answer["selected_option"],
                    int(answer["correct"]),
                )
                for answer in state["answers"]
            ],
        )
        connection.commit()
        return attempt_id
    except sqlite3.Error:
        connection.rollback()
        raise
    finally:
        connection.close()


def topic_performance(response_rows):
    performance = []
    for row in response_rows:
        accuracy = row["correct_count"] / row["total_count"]
        if accuracy >= 0.7:
            category = "strong"
        elif accuracy < 0.5:
            category = "weak"
        else:
            category = "developing"
        performance.append(
            {
                "topic": row["topic"],
                "correct": row["correct_count"],
                "total": row["total_count"],
                "accuracy": accuracy * 100,
                "category": category,
            }
        )
    return performance


def quiz_question_quotas(connection, subject, module_number):
    pdf_texts = connection.execute(
        """
        SELECT extracted_text FROM pdf_notes
        WHERE subject = ? AND module_number = ?
        """,
        (subject, module_number),
    ).fetchall()
    has_code = any(extract_code_blocks(row["extracted_text"]) for row in pdf_texts)
    has_diagram = any(
        re.search(
            r"\b(OS[Ii](?:\s+model)?|network topology|topology|DFA|finite automaton|"
            r"ER diagram|entity[- ]relationship)\b",
            row["extracted_text"],
            re.IGNORECASE,
        )
        for row in pdf_texts
    )
    if subject in CODE_SUBJECTS and has_code and has_diagram:
        return {"theory": 25, "code": 10, "diagram": 10, "scenario": 5}
    if subject in CODE_SUBJECTS and has_code:
        return {"theory": 30, "code": 10, "scenario": 10}
    if subject in CODE_SUBJECTS and has_diagram:
        return {"theory": 30, "diagram": 10, "scenario": 10}
    if subject in CODE_SUBJECTS:
        return {"theory": 40, "scenario": 10}
    return {"theory": 35, "scenario": 15}


def attempt_topic_rows(connection, attempt_id):
    rows = connection.execute(
        """
        SELECT COALESCE(NULLIF(topic, ''), 'Uncategorized') AS topic,
               SUM(is_correct) AS correct_count,
               COUNT(*) AS total_count
        FROM student_answers
        WHERE attempt_id = ?
        GROUP BY COALESCE(NULLIF(topic, ''), 'Uncategorized')
        ORDER BY topic COLLATE NOCASE
        """,
        (attempt_id,),
    ).fetchall()
    if rows:
        return rows
    return connection.execute(
        """
        SELECT COALESCE(NULLIF(topic, ''), 'Uncategorized') AS topic,
               SUM(correct) AS correct_count,
               COUNT(*) AS total_count
        FROM quiz_responses
        WHERE attempt_id = ?
        GROUP BY COALESCE(NULLIF(topic, ''), 'Uncategorized')
        ORDER BY topic COLLATE NOCASE
        """,
        (attempt_id,),
    ).fetchall()


def normalize_topic_name(topic):
    return " ".join((topic or "").casefold().split()) or "uncategorized"


def aggregate_topic_rows(rows):
    totals = {}
    for row in rows:
        topic = normalize_topic_name(row["topic"])
        counts = totals.setdefault(topic, [0, 0])
        counts[0] += row["correct_count"] or 0
        counts[1] += row["total_count"] or 0
    return [
        {
            "topic": topic,
            "correct_count": counts[0],
            "total_count": counts[1],
        }
        for topic, counts in sorted(totals.items())
    ]


def latest_attempt_weak_topics(connection, student_id, subject, module_number):
    attempt = connection.execute(
        """
        SELECT id FROM quiz_attempts
        WHERE student_id = ? AND subject = ? AND module_number = ? AND total > 0
        ORDER BY date DESC, id DESC
        LIMIT 1
        """,
        (student_id, subject, module_number),
    ).fetchone()
    if not attempt:
        return None, []
    topic_rows = aggregate_topic_rows(attempt_topic_rows(connection, attempt["id"]))
    weak_topics = [
        row["topic"]
        for row in topic_rows
        if row["correct_count"] < row["total_count"]
    ]
    return attempt["id"], weak_topics


def add_retake_question_variants(connection, subject, module_number, topics=None):
    question_status = connection.execute(
        """
        SELECT COUNT(*) AS total, COALESCE(SUM(approved), 0) AS approved
        FROM questions
        WHERE subject = ? AND module_number = ?
        """,
        (subject, module_number),
    ).fetchone()
    if (
        question_status["total"] < 50
        or question_status["total"] != question_status["approved"]
    ):
        return 0

    published_pdfs = connection.execute(
        """
        SELECT note.id, note.extracted_text, MIN(question.teacher_id) AS teacher_id
        FROM pdf_notes AS note
        JOIN questions AS question
          ON question.pdf_note_id = note.id AND question.approved = 1
        WHERE note.subject = ? AND note.module_number = ?
          AND TRIM(note.extracted_text) != ''
        GROUP BY note.id, note.extracted_text
        ORDER BY note.id
        """,
        (subject, module_number),
    ).fetchall()
    if not published_pdfs:
        return 0

    topic_keys = {
        " ".join(topic.casefold().split()) for topic in topics
    } if topics else None
    existing_keys = {
        re.sub(r"\s+", " ", row["question"]).strip().casefold()
        for row in connection.execute(
            "SELECT question FROM questions WHERE subject = ? AND module_number = ?",
            (subject, module_number),
        ).fetchall()
    }
    inserted = 0
    for pdf in published_pdfs:
        for variation in (1, 2):
            for draft in generate_pdf_question_drafts(
                pdf["extracted_text"], subject, variation=variation
            ):
                topic_key = " ".join(draft["topic"].casefold().split())
                if topic_keys is not None and topic_key not in topic_keys:
                    continue
                question_key = re.sub(
                    r"\s+", " ", draft["question"]
                ).strip().casefold()
                if question_key in existing_keys:
                    continue
                connection.execute(
                    """
                    INSERT INTO questions
                        (subject, module_number, topic, difficulty, question,
                         option1, option2, option3, option4, correct_answer,
                         explanation, from_pdf, teacher_id, approved,
                         pdf_note_id, question_type, figure_text, figure_page,
                         figure_caption, figure_number)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 1, ?, 1, ?, ?, ?, ?, ?, ?)
                    """,
                    (
                        subject,
                        module_number,
                        draft["topic"],
                        draft["difficulty"],
                        draft["question"],
                        draft["option1"],
                        draft["option2"],
                        draft["option3"],
                        draft["option4"],
                        draft["correct_answer"],
                        draft["explanation"],
                        pdf["teacher_id"],
                        pdf["id"],
                        draft["question_type"],
                        draft.get("figure_text"),
                        draft.get("figure_page"),
                        draft.get("figure_caption"),
                        draft.get("figure_number"),
                    ),
                )
                existing_keys.add(question_key)
                inserted += 1
    return inserted


def select_unseen_quiz_questions(
    connection, student_id, subject, module_number, focus_topics=None
):
    quotas = quiz_question_quotas(connection, subject, module_number)
    focus_topics = {normalize_topic_name(topic) for topic in (focus_topics or [])}
    topic_quotas = {}
    if focus_topics:
        topic_quotas = {
            question_type: int(quota * 0.7)
            for question_type, quota in quotas.items()
        }
        remainder = 35 - sum(topic_quotas.values())
        fractional = sorted(
            quotas,
            key=lambda question_type: (
                quotas[question_type] * 0.7 - topic_quotas[question_type],
                -list(quotas).index(question_type),
            ),
            reverse=True,
        )
        for question_type in fractional[:remainder]:
            topic_quotas[question_type] += 1

    seen_question_texts = {
        re.sub(r"\s+", " ", row["question"]).strip().casefold()
        for row in connection.execute(
            """
            SELECT question.question
            FROM student_seen_questions AS seen
            JOIN questions AS question ON question.id = seen.question_id
            WHERE seen.student_id = ? AND seen.subject = ?
              AND seen.module_number = ?
            """,
            (student_id, subject, module_number),
        ).fetchall()
    }
    selected_question_texts = set(seen_question_texts)
    selected = []
    remaining_focus = []
    remaining_other = []
    selected_ids = set()
    for question_type, quota in quotas.items():
        candidate_rows = connection.execute(
            """
            SELECT * FROM questions
            WHERE subject = ? AND module_number = ? AND approved = 1
              AND question_type = ?
              AND question NOT GLOB '*_____*'
              AND lower(question) NOT LIKE '%fill in the blank%'
              AND lower(question) NOT LIKE '%completes this statement%'
              AND NOT EXISTS (
                  SELECT 1 FROM student_seen_questions AS seen
                  WHERE seen.student_id = ?
                    AND seen.question_id = questions.id
                    AND seen.subject = questions.subject
                    AND seen.module_number = questions.module_number
              )
            ORDER BY RANDOM()
            """,
            (subject, module_number, question_type, student_id),
        ).fetchall()
        candidates = []
        known_question_texts = set(selected_question_texts)
        for question in candidate_rows:
            question_key = re.sub(
                r"\s+", " ", question["question"]
            ).strip().casefold()
            if question_key in known_question_texts:
                continue
            known_question_texts.add(question_key)
            candidates.append(question)
        if focus_topics:
            focus_candidates = [
                question for question in candidates
                if normalize_topic_name(question["topic"]) in focus_topics
            ]
            other_candidates = [
                question for question in candidates
                if normalize_topic_name(question["topic"]) not in focus_topics
            ]
            focus_count = min(topic_quotas[question_type], len(focus_candidates))
            type_selected = focus_candidates[:focus_count]
            remaining_focus = focus_candidates[focus_count:]
            type_selected.extend(other_candidates[:quota - focus_count])
            if len(type_selected) < quota:
                type_selected.extend(
                    remaining_focus[:quota - len(type_selected)]
                )
        else:
            type_selected = candidates[:quota]
        selected.extend(type_selected)
        selected_ids.update(question["id"] for question in type_selected)
        if focus_topics:
            remaining_focus.extend(
                question for question in focus_candidates
                if question["id"] not in selected_ids
            )
            remaining_other.extend(
                question for question in other_candidates
                if question["id"] not in selected_ids
            )
        else:
            remaining_other.extend(
                question for question in candidates
                if question["id"] not in selected_ids
            )
        selected_question_texts.update(
            re.sub(r"\s+", " ", question["question"]).strip().casefold()
            for question in type_selected
        )
    selected_texts = {
        re.sub(r"\s+", " ", question["question"]).strip().casefold()
        for question in selected
    }
    for question in remaining_focus + remaining_other:
        if len(selected) == 50:
            break
        question_key = re.sub(
            r"\s+", " ", question["question"]
        ).strip().casefold()
        if question["id"] not in selected_ids and question_key not in selected_texts:
            selected.append(question)
            selected_ids.add(question["id"])
            selected_texts.add(question_key)
    if len(selected) < 50:
        return []
    random.shuffle(selected)
    return selected


def select_retake_new_questions(
    connection, student_id, subject, module_number, previous_attempt_id,
    focus_topics,
):
    quotas = quiz_question_quotas(connection, subject, module_number)
    focus_topics = {normalize_topic_name(topic) for topic in focus_topics}
    topic_quotas = {}
    if focus_topics:
        topic_quotas = {
            question_type: int(quota * 0.7)
            for question_type, quota in quotas.items()
        }
        remainder = 35 - sum(topic_quotas.values())
        fractional = sorted(
            quotas,
            key=lambda question_type: (
                quotas[question_type] * 0.7 - topic_quotas[question_type],
                -list(quotas).index(question_type),
            ),
            reverse=True,
        )
        for question_type in fractional[:remainder]:
            topic_quotas[question_type] += 1

    seen_question_texts = {
        re.sub(r"\s+", " ", row["question"]).strip().casefold()
        for row in connection.execute(
            """
            SELECT question.question
            FROM student_seen_questions AS seen
            JOIN questions AS question ON question.id = seen.question_id
            WHERE seen.student_id = ? AND seen.subject = ?
              AND seen.module_number = ?
            """,
            (student_id, subject, module_number),
        ).fetchall()
    }
    candidates = []
    known_question_texts = set(seen_question_texts)
    for question in connection.execute(
        """
        SELECT * FROM questions
        WHERE subject = ? AND module_number = ? AND approved = 1
          AND question NOT GLOB '*_____*'
          AND lower(question) NOT LIKE '%fill in the blank%'
          AND lower(question) NOT LIKE '%completes this statement%'
          AND NOT EXISTS (
              SELECT 1 FROM student_seen_questions AS seen
              WHERE seen.student_id = ?
                AND seen.question_id = questions.id
                AND seen.subject = questions.subject
                AND seen.module_number = questions.module_number
          )
          AND NOT EXISTS (
              SELECT 1 FROM student_answers AS answer
              WHERE answer.attempt_id = ? AND answer.question_id = questions.id
          )
          AND NOT EXISTS (
              SELECT 1 FROM quiz_responses AS response
              WHERE response.attempt_id = ? AND response.question_id = questions.id
          )
        ORDER BY RANDOM()
        """,
        (
            subject,
            module_number,
            student_id,
            previous_attempt_id,
            previous_attempt_id,
        ),
    ).fetchall():
        question_key = re.sub(
            r"\s+", " ", question["question"]
        ).strip().casefold()
        if question_key in known_question_texts:
            continue
        known_question_texts.add(question_key)
        candidates.append(question)

    candidates_by_type = {}
    for question in candidates:
        candidates_by_type.setdefault(question["question_type"], []).append(question)
    question_types = list(quotas)
    question_types.extend(
        question_type
        for question_type in candidates_by_type
        if question_type not in quotas
    )
    selected = []
    remaining_focus = []
    remaining_other = []
    selected_ids = set()
    for question_type in question_types:
        type_candidates = candidates_by_type.get(question_type, [])
        focus_candidates = [
            question for question in type_candidates
            if normalize_topic_name(question["topic"]) in focus_topics
        ]
        other_candidates = [
            question for question in type_candidates
            if normalize_topic_name(question["topic"]) not in focus_topics
        ]
        quota = quotas.get(question_type, 0)
        focus_count = min(topic_quotas.get(question_type, 0), len(focus_candidates))
        type_selected = focus_candidates[:focus_count]
        type_selected.extend(
            other_candidates[:max(0, quota - len(type_selected))]
        )
        if len(type_selected) < quota:
            missing_count = quota - len(type_selected)
            type_selected.extend(
                focus_candidates[focus_count:focus_count + missing_count]
            )
        selected.extend(type_selected)
        selected_ids.update(question["id"] for question in type_selected)
        remaining_focus.extend(
            question for question in focus_candidates
            if question["id"] not in selected_ids
        )
        remaining_other.extend(
            question for question in other_candidates
            if question["id"] not in selected_ids
        )

    for question in remaining_focus + remaining_other:
        if len(selected) == 50:
            break
        if question["id"] not in selected_ids:
            selected.append(question)
            selected_ids.add(question["id"])
    random.shuffle(selected)
    return selected


def select_retake_fallback_questions(
    connection, student_id, subject, module_number,
    previous_attempt_id, focus_topics, exclude_questions,
):
    focus_topics = {normalize_topic_name(topic) for topic in focus_topics}
    seen_ids = {
        row["question_id"]
        for row in connection.execute(
            """
            SELECT question_id FROM student_seen_questions
            WHERE student_id = ? AND subject = ? AND module_number = ?
            """,
            (student_id, subject, module_number),
        ).fetchall()
    }
    previous_attempt_ids = {
        row["question_id"]
        for row in connection.execute(
            """
            SELECT question_id FROM student_answers
            WHERE attempt_id = ? AND question_id IS NOT NULL
            UNION
            SELECT question_id FROM quiz_responses
            WHERE attempt_id = ? AND question_id IS NOT NULL
            """,
            (previous_attempt_id, previous_attempt_id),
        ).fetchall()
    }
    wrong_question_ids = {
        row["question_id"]
        for row in connection.execute(
            """
            SELECT question_id FROM student_answers
            WHERE attempt_id = ? AND is_correct = 0 AND question_id IS NOT NULL
            UNION
            SELECT question_id FROM quiz_responses
            WHERE attempt_id = ? AND correct = 0 AND question_id IS NOT NULL
            """,
            (previous_attempt_id, previous_attempt_id),
        ).fetchall()
    }
    excluded_ids = {question["id"] for question in exclude_questions}
    excluded_texts = {
        re.sub(r"\s+", " ", question["question"]).strip().casefold()
        for question in exclude_questions
    }
    old_questions = []
    old_texts = set(excluded_texts)
    for question in connection.execute(
        """
        SELECT * FROM questions
        WHERE subject = ? AND module_number = ? AND approved = 1
          AND question NOT GLOB '*_____*'
          AND lower(question) NOT LIKE '%fill in the blank%'
          AND lower(question) NOT LIKE '%completes this statement%'
        ORDER BY RANDOM()
        """,
        (subject, module_number),
    ).fetchall():
        question_key = re.sub(
            r"\s+", " ", question["question"]
        ).strip().casefold()
        if (
            question["id"] not in seen_ids | previous_attempt_ids
            or question["id"] in excluded_ids
            or question_key in old_texts
        ):
            continue
        old_texts.add(question_key)
        old_questions.append(question)
    weak_wrong = [
        question for question in old_questions
        if question["id"] in wrong_question_ids
        and normalize_topic_name(question["topic"]) in focus_topics
    ]
    weak_old = [
        question for question in old_questions
        if normalize_topic_name(question["topic"]) in focus_topics
    ]
    random.shuffle(weak_wrong)
    random.shuffle(weak_old)
    ordered = []
    ordered_ids = set()
    for question in weak_wrong + weak_old + old_questions:
        if question["id"] not in ordered_ids:
            ordered.append(question)
            ordered_ids.add(question["id"])
    return ordered


def build_progress_modules(attempt_rows, answer_topic_rows, response_topic_rows):
    topics_by_attempt = {}
    for row in answer_topic_rows:
        topics_by_attempt.setdefault(row["attempt_id"], []).append(row)
    fallback_topics = {}
    for row in response_topic_rows:
        fallback_topics.setdefault(row["attempt_id"], []).append(row)

    attempts_by_module = {}
    for row in attempt_rows:
        attempt = dict(row)
        topic_rows = topics_by_attempt.get(attempt["id"])
        if not topic_rows:
            topic_rows = fallback_topics.get(attempt["id"], [])
        performance = topic_performance(aggregate_topic_rows(topic_rows))
        attempt["score_percent"] = (
            100.0 * attempt["score"] / attempt["total"]
            if attempt["total"] else 0
        )
        attempt["topic_performance"] = performance
        attempt["strong_topics"] = [
            item for item in performance if item["category"] == "strong"
        ]
        attempt["weak_topics"] = [
            item for item in performance if item["category"] == "weak"
        ]
        attempts_by_module.setdefault(attempt["module_number"], []).append(attempt)

    modules = []
    for module_number, attempts in sorted(attempts_by_module.items()):
        attempts.sort(key=lambda attempt: (attempt["date"], attempt["id"]))
        previous = None
        for index, attempt in enumerate(attempts, start=1):
            attempt["attempt_number"] = index
            attempt["bar_width"] = min(100, max(0, attempt["score_percent"]))
            attempt["improvement"] = None
            if previous:
                change = round(
                    attempt["score_percent"] - previous["score_percent"], 1
                )
                if change > 0:
                    status = "Improved!"
                    message = "Improvement: {:+g}% ↑ Improved!".format(change)
                elif change < 0:
                    status = "Need more practice"
                    message = "Improvement: {:+g}% ↓ Need more practice".format(change)
                else:
                    status = "Same level"
                    message = "No change - Same level"
                previous_by_topic = {
                    item["topic"]: item
                    for item in previous["topic_performance"]
                }
                current_by_topic = {
                    item["topic"]: item
                    for item in attempt["topic_performance"]
                }
                improved_topics = [
                    topic for topic, prior in previous_by_topic.items()
                    if prior["correct"] < prior["total"]
                    and topic in current_by_topic
                    and current_by_topic[topic]["accuracy"] > prior["accuracy"]
                ]
                attempt["improvement"] = {
                    "change": change,
                    "status": status,
                    "message": message,
                    "weak_topics_improved": improved_topics,
                }
            previous = attempt
        modules.append(
            {
                "module_number": module_number,
                "attempts": attempts,
                "latest_attempt": attempts[-1],
            }
        )
    return modules


def load_progress_modules(connection, subject, student_id=None):
    parameters = [subject]
    student_filter = ""
    if student_id is not None:
        student_filter = "AND attempt.student_id = ?"
        parameters.append(student_id)
    attempts = connection.execute(
        """
        SELECT attempt.id, attempt.student_id, attempt.module_number,
               attempt.score, attempt.total, attempt.date
        FROM quiz_attempts AS attempt
        WHERE attempt.subject = ? AND attempt.total > 0 {}
        ORDER BY attempt.student_id, attempt.module_number, attempt.date, attempt.id
        """.format(student_filter),
        parameters,
    ).fetchall()
    if not attempts:
        return {}
    attempt_student_ids = {
        attempt["id"]: attempt["student_id"] for attempt in attempts
    }
    topic_parameters = [subject]
    if student_id is not None:
        topic_parameters.append(student_id)
    topic_student_filter = (
        "AND attempt.student_id = ?" if student_id is not None else ""
    )
    answer_topics = connection.execute(
        """
        SELECT answer.attempt_id,
               COALESCE(NULLIF(answer.topic, ''), 'Uncategorized') AS topic,
               SUM(answer.is_correct) AS correct_count, COUNT(*) AS total_count
        FROM student_answers AS answer
        JOIN quiz_attempts AS attempt ON attempt.id = answer.attempt_id
        WHERE attempt.subject = ? AND attempt.total > 0 {}
        GROUP BY answer.attempt_id,
                 COALESCE(NULLIF(answer.topic, ''), 'Uncategorized')
        """.format(topic_student_filter),
        topic_parameters,
    ).fetchall()
    response_topics = connection.execute(
        """
        SELECT response.attempt_id,
               COALESCE(NULLIF(response.topic, ''), 'Uncategorized') AS topic,
               SUM(response.correct) AS correct_count, COUNT(*) AS total_count
        FROM quiz_responses AS response
        JOIN quiz_attempts AS attempt ON attempt.id = response.attempt_id
        WHERE attempt.subject = ? AND attempt.total > 0 {}
        GROUP BY response.attempt_id,
                 COALESCE(NULLIF(response.topic, ''), 'Uncategorized')
        """.format(topic_student_filter),
        topic_parameters,
    ).fetchall()
    attempts_by_student = {}
    for attempt in attempts:
        attempts_by_student.setdefault(attempt["student_id"], []).append(attempt)
    answers_by_student = {}
    for row in answer_topics:
        attempt_student_id = attempt_student_ids[row["attempt_id"]]
        answers_by_student.setdefault(attempt_student_id, []).append(row)
    responses_by_student = {}
    for row in response_topics:
        attempt_student_id = attempt_student_ids[row["attempt_id"]]
        responses_by_student.setdefault(attempt_student_id, []).append(row)
    return {
        current_student_id: build_progress_modules(
            student_attempts,
            answers_by_student.get(current_student_id, []),
            responses_by_student.get(current_student_id, []),
        )
        for current_student_id, student_attempts in attempts_by_student.items()
    }


def count_focus_questions(questions, focus_topics):
    normalized_topics = {normalize_topic_name(topic) for topic in focus_topics}
    return sum(
        normalize_topic_name(question["topic"]) in normalized_topics
        for question in questions
    )


def load_unseen_quiz_questions(student_id, subject, module_number, focus_topics=None):
    connection = get_connection()
    try:
        return select_unseen_quiz_questions(
            connection,
            student_id,
            subject,
            module_number,
            focus_topics=focus_topics,
        )
    finally:
        connection.close()


def build_retake_question_set(
    student_id, subject, module_number, previous_attempt_id, focus_topics
):
    connection = get_connection()
    try:
        new_questions = select_retake_new_questions(
            connection,
            student_id,
            subject,
            module_number,
            previous_attempt_id,
            focus_topics,
        )
    finally:
        connection.close()

    quiz_questions = list(new_questions)
    if len(quiz_questions) < 50:
        connection = get_connection()
        try:
            old_questions = select_retake_fallback_questions(
                connection,
                student_id,
                subject,
                module_number,
                previous_attempt_id,
                focus_topics,
                quiz_questions,
            )
        finally:
            connection.close()
        quiz_questions.extend(old_questions[:50 - len(quiz_questions)])
        if len(quiz_questions) < 50:
            repeat_candidates = old_questions or new_questions
            if repeat_candidates:
                quiz_questions.extend(
                    random.choices(
                        repeat_candidates[:50 - len(quiz_questions)],
                        k=50 - len(quiz_questions),
                    )
                )
    random.shuffle(quiz_questions)
    return quiz_questions[:50], {question["id"] for question in new_questions}


def save_quiz_start(
    student_id, subject, module_number, quiz_questions, new_question_ids
):
    connection = get_connection()
    try:
        new_question_ids = {
            question["id"] for question in quiz_questions
            if question["id"] in new_question_ids
        }
        insert_cursor = connection.executemany(
            """
            INSERT OR IGNORE INTO student_seen_questions
                (student_id, question_id, subject, module_number)
            VALUES (?, ?, ?, ?)
            """,
            [
                (student_id, question["id"], subject, module_number)
                for question in quiz_questions
                if question["id"] in new_question_ids
            ],
        )
        if insert_cursor.rowcount != len(new_question_ids):
            connection.rollback()
            return None, None

        attempt_cursor = connection.execute(
            """
            INSERT INTO quiz_attempts
                (student_id, subject, module_number, score, total, date)
            VALUES (?, ?, ?, 0, 0, CURRENT_TIMESTAMP)
            """,
            (student_id, subject, module_number),
        )
        student = connection.execute(
            "SELECT name, usn FROM users WHERE id = ?",
            (student_id,),
        ).fetchone()
        if not student:
            connection.rollback()
            return None, None
        connection.commit()
        return attempt_cursor.lastrowid, student
    except sqlite3.Error:
        connection.rollback()
        raise
    finally:
        connection.close()


@app.route("/student/quiz/start", methods=["POST"])
@login_required
def start_quiz():
    if current_user.role != "student":
        return render_template("home.html", access_denied=True), 403
    subject = request.form.get("subject", "").strip()
    module_value = request.form.get("module_number", "")
    try:
        module_number = int(module_value)
    except ValueError:
        module_number = 0
    if subject not in SUBJECTS or module_number not in range(1, 6):
        flash("Choose a valid subject and module.", "error")
        return redirect(url_for("student_subjects"))

    connection = get_connection()
    try:
        pdf_exists = connection.execute(
            """
            SELECT 1 FROM pdf_notes
            WHERE subject = ? AND module_number = ? LIMIT 1
            """,
            (subject, module_number),
        ).fetchone()
        if not pdf_exists:
            flash("This module is locked until the teacher uploads its PDF.", "error")
            return redirect(url_for("student_subjects"))

        completed_modules = {
            row["module_number"]
            for row in connection.execute(
                """
                SELECT DISTINCT module_number FROM quiz_attempts
                WHERE student_id = ? AND subject = ? AND total > 0
                """,
                (current_user.id, subject),
            ).fetchall()
        }
        missing_previous_module = next(
            (
                previous_module
                for previous_module in range(1, module_number)
                if previous_module not in completed_modules
            ),
            None,
        )
        if missing_previous_module is not None:
            flash(
                "Complete Module {} first to unlock this quiz.".format(
                    missing_previous_module
                ),
                "error",
            )
            return redirect(url_for("student_subjects"))

        previous_attempt_id, focus_topics = latest_attempt_weak_topics(
            connection, current_user.id, subject, module_number
        )
        approved_count = connection.execute(
            """
            SELECT COUNT(*) FROM questions
            WHERE subject = ? AND module_number = ? AND approved = 1
              AND question NOT GLOB '*_____*'
              AND lower(question) NOT LIKE '%fill in the blank%'
              AND lower(question) NOT LIKE '%completes this statement%'
            """,
            (subject, module_number),
        ).fetchone()[0]
        quiz_questions = (
            []
            if previous_attempt_id
            else select_unseen_quiz_questions(
                connection,
                current_user.id,
                subject,
                module_number,
            )
        )
    finally:
        connection.close()

    if previous_attempt_id:
        quiz_questions, new_question_ids = build_retake_question_set(
            current_user.id,
            subject,
            module_number,
            previous_attempt_id,
            focus_topics,
        )
        focus_question_count = count_focus_questions(quiz_questions, focus_topics)
        repeated_question_count = max(0, len(quiz_questions) - len(new_question_ids))
    else:
        new_question_ids = {question["id"] for question in quiz_questions}
        focus_question_count = 0
        repeated_question_count = 0

    print(
        "Quiz for Subject={} Module={} Found {} unseen questions".format(
            subject, module_number, len(quiz_questions)
        )
    )
    if len(quiz_questions) != 50:
        session.pop("active_quiz", None)
        if previous_attempt_id:
            flash(
                "This module no longer has enough active questions to reopen the previous quiz.",
                "error",
            )
        elif approved_count:
            flash(
                "This module needs 50 unseen questions in the required question-type mix. "
                "Ask your teacher to add or approve more questions.",
                "warning",
            )
        else:
            flash(
                "No approved questions yet for Module {}. Teacher has not approved AI questions.".format(
                    module_number
                ),
                "error",
            )
        return redirect(url_for("student_subjects", subject=subject))

    attempt_id, student = save_quiz_start(
        current_user.id,
        subject,
        module_number,
        quiz_questions,
        new_question_ids,
    )
    if attempt_id is None:
        if previous_attempt_id:
            quiz_questions, new_question_ids = build_retake_question_set(
                current_user.id,
                subject,
                module_number,
                previous_attempt_id,
                focus_topics,
            )
        else:
            quiz_questions = load_unseen_quiz_questions(
                current_user.id,
                subject,
                module_number,
            )
            new_question_ids = {question["id"] for question in quiz_questions}
        if len(quiz_questions) == 50:
            attempt_id, student = save_quiz_start(
                current_user.id,
                subject,
                module_number,
                quiz_questions,
                new_question_ids,
            )
            focus_question_count = count_focus_questions(quiz_questions, focus_topics)
            repeated_question_count = max(
                0, len(quiz_questions) - len(new_question_ids)
            )
    if attempt_id is None:
        flash(
            "Another quiz start reserved these questions. Please try again.",
            "warning",
        )
        return redirect(url_for("student_subjects", subject=subject))

    points_connection = get_connection()
    try:
        points_row = points_connection.execute(
            "SELECT total FROM points WHERE user_id = ?",
            (current_user.id,),
        ).fetchone()
    finally:
        points_connection.close()

    state = {
        "student_id": int(current_user.id),
        "student_name": student["name"],
        "usn": student["usn"] or "",
        "subject": subject,
        "module_number": module_number,
        "attempt_id": attempt_id,
        "question_pool_ids": [question["id"] for question in quiz_questions],
        "improvement_quiz": previous_attempt_id is not None,
        "focus_topics": focus_topics,
        "focus_question_count": focus_question_count,
        "repeated_question_count": repeated_question_count,
        "asked_ids": [],
        "asked_slots": [],
        "answers": [],
        "wrong_by_topic": {},
        "correct_count": 0,
        "points": 0,
        "total_points": points_row["total"] if points_row else 0,
        "option_orders": {},
        "reviewing_question": False,
    }
    connection = get_connection()
    try:
        question = choose_next_question(connection, state, "Medium")
    finally:
        connection.close()
    if not question:
        session.pop("active_quiz", None)
        flash(
            "No approved questions yet for Module {}. Teacher has not approved AI questions.".format(
                module_number
            ),
            "error",
        )
        return redirect(url_for("student_subjects"))

    state["feedback"] = None
    session["active_quiz"] = state
    return redirect(url_for("take_quiz"))


def render_active_quiz(state):
    connection = get_connection()
    try:
        question = connection.execute(
            """
            SELECT * FROM questions
            WHERE id = ? AND subject = ? AND module_number = ? AND approved = 1
            """,
            (
                state["current_question_id"],
                state["subject"],
                state["module_number"],
            ),
        ).fetchone()
        if question:
            question = dict(question)
            question["figure_image_path"] = question_figure_image_path(
                connection, question
            )
    finally:
        connection.close()
    if not question:
        session.pop("active_quiz", None)
        abort(409, "The current quiz question is no longer available.")
    options = [
        {"key": key, "text": question[key]}
        for key in state["option_order"]
    ]
    recorded_answer = next(
        (
            answer
            for answer in state["answers"]
            if answer["question_id"] == question["id"]
        ),
        None,
    )
    feedback = state.get("feedback")
    if state.get("reviewing_question") and recorded_answer:
        feedback = {
            "correct": recorded_answer["correct"],
            "message": (
                "Answer recorded. Correct."
                if recorded_answer["correct"]
                else "Answer recorded. Incorrect."
            ),
            "show_support": False,
        }
    return render_template(
        "take_quiz.html",
        state=state,
        question=question,
        options=options,
        question_number=state["asked_ids"].index(question["id"]) + 1,
        selected_answer=(
            recorded_answer["selected_option"] if recorded_answer else None
        ),
        feedback=feedback,
        student_name=state["student_name"],
        usn=state["usn"],
    )


@app.route("/student/quiz")
@login_required
def take_quiz():
    if current_user.role != "student":
        return render_template("home.html", access_denied=True), 403
    state = session.get("active_quiz")
    if not state or state.get("student_id") != int(current_user.id):
        flash("Select a subject and module to start a quiz.", "error")
        return redirect(url_for("student_subjects"))
    pool_ids = state.get("question_pool_ids")
    if not isinstance(pool_ids, list) or state.get("current_question_id") not in pool_ids:
        session.pop("active_quiz", None)
        flash("Start a new quiz to receive a fresh question set.", "warning")
        return redirect(url_for("student_subjects"))
    connection = get_connection()
    try:
        quiz_questions = connection.execute(
            """
            SELECT * FROM questions
            WHERE subject = ? AND module_number = ? AND approved = 1
            """,
            (state["subject"], state["module_number"]),
        ).fetchall()
    finally:
        connection.close()
    print(
        "Quiz for Subject={} Module={} Found {} questions".format(
            state["subject"], state["module_number"], len(quiz_questions)
        )
    )
    if not quiz_questions:
        session.pop("active_quiz", None)
        flash(
            "No approved questions yet for Module {}. Teacher has not approved AI questions.".format(
                state["module_number"]
            ),
            "error",
        )
        return redirect(
            url_for("student_subjects", subject=state["subject"])
        )
    return render_active_quiz(state)


@app.route("/student/quiz/navigate", methods=["POST"])
@login_required
def navigate_quiz_question():
    if current_user.role != "student":
        return jsonify({"error": "Student account required."}), 403
    state = session.get("active_quiz")
    if not state or state.get("student_id") != int(current_user.id):
        return jsonify({"error": "There is no active quiz."}), 400
    asked_ids = state.get("asked_ids", [])
    try:
        current_index = asked_ids.index(state["current_question_id"])
    except (ValueError, KeyError):
        abort(409, "The current quiz question is unavailable.")

    direction = request.form.get("direction")
    target_index = current_index - 1 if direction == "previous" else current_index + 1
    if direction not in ("previous", "next") or not 0 <= target_index < len(asked_ids):
        return jsonify({"error": "There is no question in that direction."}), 400

    target_id = asked_ids[target_index]
    state["current_question_id"] = target_id
    state["option_order"] = state["option_orders"][str(target_id)]
    state["reviewing_question"] = target_index < len(asked_ids) - 1
    session["active_quiz"] = state
    return jsonify({"next_url": url_for("take_quiz")})


@app.route("/student/quiz/cheating-log", methods=["POST"])
@login_required
def log_quiz_event():
    if current_user.role != "student":
        return jsonify({"error": "Student account required."}), 403
    state = session.get("active_quiz")
    if not state or state.get("student_id") != int(current_user.id):
        return jsonify({"error": "There is no active quiz."}), 400
    payload = request.get_json()
    event_type = payload.get("event") if isinstance(payload, dict) else None
    if event_type == "tab_change":
        state["tab_change_count"] = state.get("tab_change_count", 0) + 1
        event_type = "tab_change_{}".format(state["tab_change_count"])
    elif event_type == "screenshot_attempt":
        pass
    else:
        return jsonify({"error": "Invalid quiz event."}), 400

    connection = get_connection()
    try:
        connection.execute(
            """
            INSERT INTO cheating_logs
                (student_id, subject, module_number, event_type, attempt_id)
            VALUES (?, ?, ?, ?, ?)
            """,
            (
                current_user.id,
                state["subject"],
                state["module_number"],
                event_type,
                state["attempt_id"],
            ),
        )
        connection.commit()
    except sqlite3.Error:
        connection.rollback()
        raise
    finally:
        connection.close()

    session["active_quiz"] = state
    return jsonify({"count": state.get("tab_change_count", 0)})


@app.route("/student/quiz/answer", methods=["POST"])
@login_required
def submit_quiz_answer():
    if current_user.role != "student":
        return render_template("home.html", access_denied=True), 403
    state = session.get("active_quiz")
    if not state or state.get("student_id") != int(current_user.id):
        abort(400, "There is no active quiz.")
    if state.get("reviewing_question"):
        abort(409, "Reviewed answers cannot be submitted again.")
    pool_ids = state.get("question_pool_ids")
    if not isinstance(pool_ids, list) or state.get("current_question_id") not in pool_ids:
        session.pop("active_quiz", None)
        flash("Start a new quiz to receive a fresh question set.", "warning")
        return redirect(url_for("student_subjects"))
    connection = get_connection()
    try:
        question = connection.execute(
            """
            SELECT * FROM questions
            WHERE id = ? AND subject = ? AND module_number = ? AND approved = 1
            """,
            (
                state["current_question_id"],
                state["subject"],
                state["module_number"],
            ),
        ).fetchone()
        if not question:
            session.pop("active_quiz", None)
            abort(409, "The current quiz question is no longer available.")

        selected_option = request.form.get("answer", "")
        if selected_option not in (
            "option1", "option2", "option3", "option4"
        ):
            flash("Select one answer before continuing.", "error")
            return redirect(url_for("take_quiz"))
        if selected_option not in ("option1", "option2", "option3", "option4"):
            selected_option = ""
        is_correct = selected_option == question["correct_answer"]
        displayed_options = state["option_order"]
        selected_label = None
        if selected_option:
            selected_position = displayed_options.index(selected_option)
            selected_label = "Option {} - {}".format(
                chr(65 + selected_position), question[selected_option]
            )
        correct_position = displayed_options.index(question["correct_answer"])
        correct_label = "Option {} - {}".format(
            chr(65 + correct_position), question[question["correct_answer"]]
        )
        connection.execute(
            """
            INSERT INTO student_answers
                (student_id, student_name, usn, subject, module_number,
                 question_id, question_text, question_number, student_selected_option,
                 correct_option, topic, is_correct, attempt_id)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                current_user.id,
                state["student_name"],
                state["usn"],
                state["subject"],
                state["module_number"],
                question["id"],
                question["question"],
                len(state["answers"]) + 1,
                selected_label,
                correct_label,
                question["topic"],
                int(is_correct),
                state["attempt_id"],
            ),
        )
        if is_correct:
            connection.execute(
                "INSERT OR IGNORE INTO points (user_id, total) VALUES (?, 0)",
                (current_user.id,),
            )
            connection.execute(
                "UPDATE points SET total = total + 10 WHERE user_id = ?",
                (current_user.id,),
            )
        connection.commit()
        total_points_row = connection.execute(
            "SELECT total FROM points WHERE user_id = ?",
            (current_user.id,),
        ).fetchone()
        state["total_points"] = (
            total_points_row["total"] if total_points_row else 0
        )
        topic_key = question["topic"].casefold()
        state["points"] = state.get("points", state.get("correct_count", 0) * 10)
        if not is_correct:
            state["wrong_by_topic"][topic_key] = (
                state["wrong_by_topic"].get(topic_key, 0) + 1
            )
        else:
            state["correct_count"] += 1
            state["points"] += 10
        state["answers"].append(
            {
                "question_id": question["id"],
                "topic": question["topic"],
                "selected_option": selected_option or None,
                "correct": is_correct,
            }
        )

        wrong_count = state["wrong_by_topic"].get(topic_key, 0)
        show_support = not is_correct and wrong_count >= 2
        if is_correct:
            feedback = {
                "correct": True,
                "message": "Correct. The next question will be more challenging when available.",
                "show_support": False,
            }
            target_difficulty = {
                "Easy": "Medium",
                "Medium": "Hard",
                "Hard": "Hard",
            }[question["difficulty"]]
            preferred_topic = None
        elif show_support:
            feedback = {
                "correct": False,
                "message": "This is the second incorrect answer on this topic. Try the next easy question.",
                "show_support": True,
                "topic": question["topic"],
                "correct_answer": question[question["correct_answer"]],
                "explanation": question["explanation"],
            }
            target_difficulty = "Easy"
            preferred_topic = question["topic"]
        else:
            feedback = {
                "correct": False,
                "message": "Not quite. The next question will be easier when available.",
                "show_support": False,
            }
            target_difficulty = {
                "Hard": "Medium",
                "Medium": "Easy",
                "Easy": "Easy",
            }[question["difficulty"]]
            preferred_topic = None
        next_question = choose_next_question(
            connection,
            state,
            target_difficulty,
            preferred_topic=preferred_topic,
        )
        if next_question:
            state["feedback"] = feedback
            state["reviewing_question"] = False
            session["active_quiz"] = state
            next_url = url_for("take_quiz")
        else:
            next_url = None
    finally:
        connection.close()

    if next_url is None:
        attempt_id = save_quiz_attempt(state)
        session.pop("active_quiz", None)
        next_url = url_for("quiz_result", attempt_id=attempt_id)
    if request.headers.get("X-Requested-With") == "XMLHttpRequest":
        return jsonify(
            {
                "correct": is_correct,
                "points": state["points"],
                "total_points": state["total_points"],
                "next_url": next_url,
            }
        )
    return redirect(next_url)


@app.route("/student/quiz/result/<int:attempt_id>")
@login_required
def quiz_result(attempt_id):
    if current_user.role != "student":
        return render_template("home.html", access_denied=True), 403
    connection = get_connection()
    try:
        attempt = connection.execute(
            """
            SELECT * FROM quiz_attempts
            WHERE id = ? AND student_id = ?
            """,
            (attempt_id, current_user.id),
        ).fetchone()
        if not attempt:
            abort(404)
        responses = connection.execute(
            """
            SELECT topic, SUM(correct) AS correct_count, COUNT(*) AS total_count
            FROM quiz_responses
            WHERE attempt_id = ?
            GROUP BY topic ORDER BY topic COLLATE NOCASE
            """,
            (attempt_id,),
        ).fetchall()
        notes = connection.execute(
            """
            SELECT id, pdf_filename FROM pdf_notes
            WHERE subject = ? AND module_number = ?
            ORDER BY upload_date DESC
            """,
            (attempt["subject"], attempt["module_number"]),
        ).fetchall()
    finally:
        connection.close()
    performance = topic_performance(responses)
    return render_template(
        "quiz_result.html",
        attempt=attempt,
        performance=performance,
        strong_topics=[item for item in performance if item["category"] == "strong"],
        weak_topics=[item for item in performance if item["category"] == "weak"],
        notes=notes,
    )


@app.route("/teacher/students/<int:student_id>")
@teacher_required
def student_progress(student_id):
    subject = current_user_subject()
    connection = get_connection()
    try:
        student = connection.execute(
            "SELECT id, name, usn, email FROM users WHERE id = ? AND role = 'student'",
            (student_id,),
        ).fetchone()
        if not student:
            abort(404)
        progress_by_student = load_progress_modules(
            connection, subject, student_id=student_id
        )
    finally:
        connection.close()
    progress_modules = progress_by_student.get(student_id, [])
    return render_template(
        "student_progress.html",
        student=student,
        subject=subject,
        progress_modules=progress_modules,
    )


def teacher_report_data(student_id):
    subject = current_user_subject()
    connection = get_connection()
    try:
        student = connection.execute(
            "SELECT id, name, usn, email FROM users WHERE id = ? AND role = 'student'",
            (student_id,),
        ).fetchone()
        if not student:
            abort(404)
        attempts = connection.execute(
            """
            SELECT id, subject, module_number,
                   CASE WHEN total > 0 THEN score ELSE COALESCE((
                       SELECT SUM(is_correct) FROM student_answers
                       WHERE student_answers.attempt_id = quiz_attempts.id
                   ), 0) END AS score,
                   CASE WHEN total > 0 THEN total ELSE (
                       SELECT COUNT(*) FROM student_answers
                       WHERE student_answers.attempt_id = quiz_attempts.id
                   ) END AS total,
                   date,
                   CASE WHEN total > 0 THEN 1 ELSE 0 END AS completed
            FROM quiz_attempts
            WHERE student_id = ? AND subject = ?
            ORDER BY date DESC, id DESC
            """,
            (student_id, subject),
        ).fetchall()
        selected_id = request.args.get("attempt_id", type=int)
        if selected_id is not None:
            attempt = next(
                (item for item in attempts if item["id"] == selected_id), None
            )
            if attempt is None:
                abort(404)
        else:
            attempt = attempts[0] if attempts else None
        answers = []
        cheating_count = 0
        if attempt:
            answers = connection.execute(
                """
                SELECT question_text, question_number, student_selected_option,
                       correct_option, is_correct, topic, attempt_date
                FROM student_answers
                WHERE attempt_id = ?
                ORDER BY id
                """,
                (attempt["id"],),
            ).fetchall()
            cheating_count = connection.execute(
                "SELECT COUNT(*) FROM cheating_logs WHERE attempt_id = ?",
                (attempt["id"],),
            ).fetchone()[0]
    finally:
        connection.close()

    answer_filter = request.args.get("filter", "all")
    if answer_filter not in ("all", "wrong", "correct"):
        answer_filter = "all"
    displayed_answers = [
        answer for answer in answers
        if answer_filter == "all"
        or (answer_filter == "correct" and answer["is_correct"])
        or (answer_filter == "wrong" and not answer["is_correct"])
    ]
    topic_rows = {}
    for answer in answers:
        topic = answer["topic"] or "Uncategorized"
        counts = topic_rows.setdefault(topic, {"topic": topic, "correct_count": 0, "total_count": 0})
        counts["correct_count"] += int(answer["is_correct"])
        counts["total_count"] += 1
    performance = topic_performance(list(topic_rows.values()))
    return {
        "student": student,
        "subject": subject,
        "attempts": attempts,
        "attempt": attempt,
        "answers": displayed_answers,
        "answer_filter": answer_filter,
        "correct_count": sum(int(answer["is_correct"]) for answer in answers),
        "wrong_count": sum(not answer["is_correct"] for answer in answers),
        "answer_count": len(answers),
        "score_percent": (
            100.0 * sum(int(answer["is_correct"]) for answer in answers) / len(answers)
            if answers else 0
        ),
        "cheating_count": cheating_count,
        "strong_topics": [item for item in performance if item["category"] == "strong"],
        "weak_topics": [item for item in performance if item["category"] == "weak"],
    }


@app.route("/teacher/students/<int:student_id>/report")
@teacher_required
def student_full_report(student_id):
    report = teacher_report_data(student_id)
    return render_template("student_full_report.html", **report)


@app.route("/teacher/students/<int:student_id>/report/<report_format>")
@teacher_required
def download_student_report(student_id, report_format):
    if report_format not in ("csv", "pdf"):
        abort(404)
    report = teacher_report_data(student_id)
    attempt = report["attempt"]
    if not attempt:
        abort(404)
    filename = "student-{}-module-{}-report.{}".format(
        student_id, attempt["module_number"], report_format
    )
    output = BytesIO()
    if report_format == "csv":
        csv_output = StringIO()
        writer = csv.writer(csv_output)
        writer.writerow(["Student Full Report"])
        writer.writerow(
            [
                "Student",
                report["student"]["name"],
                "USN",
                report["student"]["usn"] or "",
                "Subject",
                report["subject"],
                "Module",
                attempt["module_number"],
            ]
        )
        writer.writerow(
            [
                "Total",
                attempt["total"],
                "Correct",
                report["correct_count"],
                "Wrong",
                report["wrong_count"],
                "Score (%)",
                "{:.1f}".format(
                    attempt["score"] * 100.0 / attempt["total"]
                    if attempt["total"] else 0
                ),
            ]
        )
        writer.writerow(
            ["Strong Topics"] + [
                "{} ({:.0f}%)".format(item["topic"], item["accuracy"])
                for item in report["strong_topics"]
            ]
        )
        writer.writerow(
            ["Weak Topics"] + [
                "{} ({:.0f}%)".format(item["topic"], item["accuracy"])
                for item in report["weak_topics"]
            ]
        )
        writer.writerow(["Quiz restriction events", report["cheating_count"]])
        writer.writerow([])
        writer.writerow(
            [
                "Student",
                "USN",
                "Subject",
                "Module",
                "Question Number",
                "Question",
                "Student Answer",
                "Correct Answer",
                "Status",
                "Attempt Date",
            ]
        )
        for answer in report["answers"]:
            writer.writerow(
                [
                    report["student"]["name"],
                    report["student"]["usn"] or "",
                    report["subject"],
                    attempt["module_number"],
                    answer["question_number"],
                    answer["question_text"],
                    answer["student_selected_option"] or "No answer",
                    answer["correct_option"],
                    "CORRECT" if answer["is_correct"] else "WRONG",
                    answer["attempt_date"],
                ]
            )
        output = BytesIO(csv_output.getvalue().encode("utf-8-sig"))
        return send_file(
            output,
            mimetype="text/csv",
            as_attachment=True,
            download_name=filename,
        )

    from reportlab.lib import colors
    from reportlab.lib.enums import TA_LEFT
    from reportlab.lib.pagesizes import letter
    from reportlab.lib.styles import ParagraphStyle, getSampleStyleSheet
    from reportlab.lib.units import inch
    from reportlab.platypus import (
        Paragraph,
        SimpleDocTemplate,
        Spacer,
        Table,
        TableStyle,
    )
    from xml.sax.saxutils import escape

    document = SimpleDocTemplate(
        output,
        pagesize=letter,
        rightMargin=0.55 * inch,
        leftMargin=0.55 * inch,
        topMargin=0.55 * inch,
        bottomMargin=0.55 * inch,
    )
    styles = getSampleStyleSheet()
    question_style = ParagraphStyle(
        "QuestionReport", parent=styles["BodyText"], alignment=TA_LEFT, leading=12
    )
    story = [
        Paragraph("Student Full Report", styles["Title"]),
        Paragraph(
            "{} ({}) — {} · Module {}".format(
                escape(report["student"]["name"]),
                escape(report["student"]["usn"] or "No USN"),
                escape(report["subject"]),
                attempt["module_number"],
            ),
            styles["Heading2"],
        ),
        Paragraph(
            "Total: {} · Correct: {} · Wrong: {} · Score: {:.1f}%".format(
                attempt["total"],
                report["correct_count"],
                report["wrong_count"],
                attempt["score"] * 100.0 / attempt["total"] if attempt["total"] else 0,
            ),
            styles["BodyText"],
        ),
        Paragraph(
            "Strong topics: {}".format(
                escape(", ".join(
                    "{} ({:.0f}%)".format(item["topic"], item["accuracy"])
                    for item in report["strong_topics"]
                ) or "None identified")
            ),
            styles["BodyText"],
        ),
        Paragraph(
            "Weak topics: {}".format(
                escape(", ".join(
                    "{} ({:.0f}%)".format(item["topic"], item["accuracy"])
                    for item in report["weak_topics"]
                ) or "None identified")
            ),
            styles["BodyText"],
        ),
        Paragraph(
            "Quiz restriction events: {}".format(report["cheating_count"]),
            styles["BodyText"],
        ),
        Spacer(1, 0.15 * inch),
    ]
    table_rows = [[
        Paragraph("<b>Question and answers</b>", question_style),
        Paragraph("<b>Status</b>", question_style),
    ]]
    for index, answer in enumerate(report["answers"], 1):
        body = (
            "<b>Q{}.</b> {}<br/>Her answer: {}<br/>Correct answer: {}"
        ).format(
            answer["question_number"] or index,
            escape(answer["question_text"]).replace("\n", "<br/>"),
            escape(answer["student_selected_option"] or "No answer"),
            escape(answer["correct_option"]),
        )
        table_rows.append(
            [
                Paragraph(body, question_style),
                Paragraph(
                    "<font color='{}'><b>{}</b></font>".format(
                        "#198754" if answer["is_correct"] else "#dc3545",
                        "CORRECT" if answer["is_correct"] else "WRONG",
                    ),
                    question_style,
                ),
            ]
        )
    table = Table(table_rows, colWidths=[6.0 * inch, 1.0 * inch], repeatRows=1)
    table.setStyle(TableStyle([
        ("GRID", (0, 0), (-1, -1), 0.35, colors.lightgrey),
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
        ("BACKGROUND", (0, 0), (-1, 0), colors.whitesmoke),
        ("LEFTPADDING", (0, 0), (-1, -1), 6),
        ("RIGHTPADDING", (0, 0), (-1, -1), 6),
        ("TOPPADDING", (0, 0), (-1, -1), 6),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 6),
    ]))
    story.append(table)
    document.build(story)
    output.seek(0)
    return send_file(
        output,
        mimetype="application/pdf",
        as_attachment=True,
        download_name=filename,
    )


@app.route("/logout")
@login_required
def logout():
    session.pop("active_quiz", None)
    logout_user()
    flash("You have been logged out.", "success")
    return redirect(url_for("login"))


if __name__ == "__main__":
    init_db()
    app.run(debug=True)
