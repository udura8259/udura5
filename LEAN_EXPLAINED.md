# What Lean is, for a reader who has never used a proof assistant

This page explains the ideas behind the file `Pythagoras.lean`: what a proof
assistant is, how Lean understands a mathematical statement, what a tactic is,
and why you can trust the result. No previous experience with Lean is assumed.

## 1. A proof assistant is a proof checker with a language for writing proofs

In ordinary mathematics, a proof is checked by people. A proof assistant is a
program that checks a proof mechanically. You write the statement and the proof
in a formal language, and the program either accepts it or reports the exact
place where the argument does not follow.

The important consequence is that "the proof compiles" is a much stronger claim
than "the proof looks right". The computer has verified every step down to the
axioms. It also means a proof assistant is unforgiving: a step that a human
reader would fill in from context has to be written out.

Lean 4 is one such proof assistant, and Mathlib is its library of mathematics.

## 2. Statements are types, and proofs are terms

Lean is built on a simple and surprisingly literal idea, often called the
Curry-Howard correspondence:

* A mathematical statement is a **type**.
* A proof of that statement is an **element** (a "term") of that type.
* Checking the proof means type-checking that element.

So the statement "for all real numbers `a` and `b`, `(a + b)^2 = a^2 + 2*a*b + b^2`"
is a type, and a proof of it is an expression whose type is that type. If the
expression does not have that type, the file does not compile. A statement with
no proof is a type with no element: an empty type, impossible to inhabit.

This is why the file in this repository begins with `structure Vec2` and
`def dot`: those are types and functions, and the theorems are statements about
them, each one a type that the proof after `:=` has to inhabit.

You can see the shape of a statement at any time. For example,
`example (a b : ℝ) : (a + b)^2 = a^2 + 2*a*b + b^2` is a type; the word after
the final `:=` is the element of that type.

## 3. What the words in the file mean

A few Lean keywords carry the structure of the argument:

* `def` starts a definition: it introduces a new name for a value or a function.
* `theorem` starts a theorem. The statement comes first, then `:=`, then the
  proof.
* `have h : P := proof` introduces an intermediate statement `P`, proved right
  there, and gives it the name `h` for later use. This is how a Lean proof is
  organised like a written argument: small claims first, then the conclusion.
* `by` switches from "here is a term" to "here is a tactic script".
* `example` is a theorem without a name, used for spot checks.

Types are written after a colon: `(u : Vec2)` means "let `u` be a point of the
plane". The arrow `→` is the type of functions, so `Vec2 → Vec2 → ℝ` is a
function of two points returning a real number.

## 4. Tactics: how the proof is actually built

Writing the element of a type by hand, term by term, quickly becomes
unreadable. Lean therefore offers **tactics**: small commands that act on the
current goal. A goal is a statement that still has to be proved. A tactic
transforms the goal, or the hypotheses, until nothing is left.

The tactics used in this file:

| Tactic | What it does |
| --- | --- |
| `simp only [dot]` | Replace the definition `dot` by its body, and nothing else |
| `rw [h]` | Rewrite with the equation `h` (replace its left side by its right side) |
| `ring` | Prove a polynomial identity over a commutative ring by normalising both sides |
| `ext` | Prove two structures equal by proving their fields equal |
| `calc` | Write a chain of equalities, like a calculation on paper |
| `exact e` | Close the goal with the term `e` |
| `linarith`, `nlinarith`, `norm_num`, `omega` | Other common tactics: linear arithmetic, nonlinear arithmetic, numeric evaluation, integer arithmetic |

A tactic script is a term in disguise: when the file is checked, the tactics
are run and the resulting proof term is what the kernel sees. That is essential
for trust, as the next section explains.

## 5. The kernel: why the answer can be trusted

Lean is split into two parts:

* The **elaborator** is the clever part. It parses what you wrote, fills in
  implicit arguments, runs tactics, and builds a proof term.
* The **kernel** is the small, simple part. It takes the proof term and checks
  that it really has the claimed type, using only the rules of the foundations.

Everything the elaborator produces must pass the kernel. If a tactic had a bug
and produced an invalid proof term, the kernel would reject the file. So the
trusted base is the kernel and the axioms, not the thousands of lines of tactic
code. This arrangement is sometimes called the de Bruijn criterion: a proof
assistant should produce an object that can be checked by a small independent
program.

The kernel does not check that the statement is the one you wanted, only that
the proof proves the statement you wrote. Reading the statement carefully is
still a human job.

## 6. `sorry`, axioms, and what "no sorry" means

* `sorry` is a placeholder that closes any goal, and it emits a warning. It is
  how people write a proof skeleton and fill it in later. A file containing
  `sorry` is unfinished, and `#print axioms` will report `sorryAx`.
* An `axiom` is a statement accepted without proof. Mathlib's foundations
  include a few, for classical logic and quotient types: `propext`,
  `Classical.choice` and `Quot.sound`. Lean's own logic is built from these.
* `#print axioms my_theorem` lists every axiom a theorem depends on. For the
  theorems in this repository the answer is exactly those three standard
  axioms, which is the strongest statement available: no new assumption was
  smuggled in.

So "no sorry and no new axioms" means: every step follows from the foundations
by checked reasoning, and nothing was assumed along the way.

## 7. Mathlib

Mathlib is the community library for Lean 4. It contains a large part of
undergraduate and graduate mathematics, from the real numbers and linear
algebra to measure theory and algebraic geometry, together with thousands of
tactics and lemmas.

This repository imports two Mathlib modules: `Mathlib.Data.Real.Basic` for the
real numbers `ℝ`, and `Mathlib.Tactic.Ring` for the `ring` tactic. Everything
else, including the plane, the dot product and the theorem, is in
`Pythagoras.lean`.

Mathlib is big, which is why the instructions in the README run
`lake exe cache get` first: that downloads the compiled library instead of
compiling it from source.

## 8. How the pieces fit together

Lean files are organised into a **project**:

* `lean-toolchain` names the exact Lean version, so that everyone checks the
  file with the same compiler.
* `lakefile.toml` lists the libraries and the dependencies (here, Mathlib at a
  fixed version).
* `lake-manifest.json` records the exact commits resolved from that lakefile.
* `lake` is the build tool: `lake build` compiles the project and checks every
  proof in it.

Because the versions are pinned, "it compiles" is a reproducible claim: anyone
with the same Lean and the same Mathlib can run `lake build` and get the same
result.

## 9. What it feels like to use Lean

Two things surprise newcomers.

First, statements become longer. "The triangle is right-angled" must be turned
into a precise statement about a dot product being zero. Most of the skill is in
choosing a formulation that is both faithful to the mathematics and convenient
to use.

Second, proof styles differ. Some proofs use automation (`ring`, `linarith`,
`simp`, and Mathlib's powerful `omega` and `grind`), and read like a
calculation. Others are written step by step with `have` and explicit lemmas,
and read like an essay. The proof in this repository is deliberately of the
second kind: it is a teaching proof, written so that a reader can follow it, and
ordinary algebra does the work.

## 10. Where to go next

* The Lean 4 manual and the book "Theorem Proving in Lean 4" teach the language.
* "Mathematics in Lean" teaches how to do mathematics in Mathlib.
* The Mathlib documentation site lets you search for lemmas: this is how most
  Lean proofs are actually written.
