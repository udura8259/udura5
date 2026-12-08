# The Pythagorean Theorem in Lean 4

A complete, machine-checked proof of the Pythagorean theorem for right
triangles in the plane, written in Lean 4 on top of Mathlib.

The proof has no `sorry`, declares no new axioms, and compiles without errors
or warnings. It is not a one-line appeal to a library theorem: the file defines
the plane, the dot product, squared length and squared distance, proves the
algebraic lemmas it needs, and then gives the theorem with every step visible.

Contents of this repository:

| File | What it is |
| --- | --- |
| `Pythagoras.lean` | The whole proof, in one file |
| `README.md` | This page: the statement, how to check it, and a walkthrough |
| `LEAN_EXPLAINED.md` | What a proof assistant is and how Lean works, for beginners |
| `APPLICATIONS.md` | Where Lean is used outside of exercises like this one |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Build configuration |

## The statement that is proved

For three points `A`, `B`, `C` in the real plane, if the angle at `A` is a
right angle, then the square of the side `BC` is the sum of the squares of the
sides `AB` and `AC`:

```lean
theorem pythagoras (A B C : Vec2) (h : (B.sub A).dot (C.sub A) = 0) :
    distSq B C = distSq A B + distSq A C
```

The hypothesis `(B.sub A).dot (C.sub A) = 0` says that the vector from `A` to
`B` and the vector from `A` to `C` are perpendicular. That is the standard
algebraic way to say "the angle at `A` is a right angle", because the dot
product of two vectors is the product of their lengths times the cosine of the
angle between them.

The file also proves the converse (`pythagoras_converse`: if the squares
satisfy that equation, the angle is a right angle), a corollary for triangles
with legs on the coordinate axes (`pythagoras_axes`), and evaluates the 3-4-5
triangle.

## How to check it

Requirements: Lean 4 and a network connection for the first build.

```bash
# 1. Fetch the Lean version named in lean-toolchain
elan toolchain install leanprover/lean4:v4.24.0

# 2. Download the precompiled Mathlib binaries (a few GB, one time only)
lake exe cache get

# 3. Check the proof
lake build
```

On success the last line is:

```
Build completed successfully (744 jobs).
```

The only imports are two Mathlib modules, so the file itself checks in well
under a minute once Mathlib is available:

```lean
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
```

Versions used for the recorded run below:

| Component | Version |
| --- | --- |
| Lean | 4.24.0 (x86_64-unknown-linux-gnu) |
| Mathlib | v4.24.0 (commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) |
| Build command | `lake build` |

### The axiom audit

Lean can report which axioms a theorem depends on. Adding the commands

```lean
#print axioms Pythagoras.Vec2.normSq_add
#print axioms Pythagoras.Vec2.pythagoras
#print axioms Pythagoras.Vec2.pythagoras_converse
```

prints:

```
'Pythagoras.Vec2.normSq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pythagoras.Vec2.pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pythagoras.Vec2.pythagoras_converse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Those three are the standard axioms of Lean's foundations for classical logic
and quotient types. They come from the library, not from this file. In
particular there is no `sorryAx`, which is what an unfinished proof would
leave behind.

## A walkthrough for a reader who knows high-school geometry

This section explains what the Lean code does, in the order it does it, and
what each piece means geometrically. The Lean keywords are explained as they
come up; `LEAN_EXPLAINED.md` has the general background.

### Step 1: the plane is a pair of real numbers

```lean
structure Vec2 where
  x : ℝ
  y : ℝ
```

`structure` introduces a new type. A value of type `Vec2` is a pair of real
numbers `x` and `y`, so `Vec2` is the plane with coordinates. `ℝ` is the type
of real numbers, which Mathlib provides.

The first lemma says two points are equal once their coordinates are equal:

```lean
@[ext]
theorem ext {u v : Vec2} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u
  cases v
  simp_all
```

`theorem` introduces a theorem, stated after the colon and proved after `:=`.
The `@[ext]` attribute registers the lemma so that the tactic `ext` can use it
later to prove two points equal by proving their coordinates equal.

### Step 2: three operations on points

```lean
def add (u v : Vec2) : Vec2 := ⟨u.x + v.x, u.y + v.y⟩
def sub (u v : Vec2) : Vec2 := ⟨u.x - v.x, u.y - v.y⟩
def dot (u v : Vec2) : ℝ := u.x * v.x + u.y * v.y
def normSq (u : Vec2) : ℝ := u.x * u.x + u.y * u.y
def distSq (p q : Vec2) : ℝ := (q.sub p).normSq
```

`def` introduces a definition. `⟨..., ...⟩` builds a `Vec2` from two numbers,
which are its `x` and `y` coordinates.

`dot` is the dot product, written out coordinate by coordinate. `normSq u` is
`u.dot u` written out, the squared length of the vector `u`. Using the squared
length instead of the length avoids square roots, and the Pythagorean theorem
is a statement about squares anyway. `distSq p q` is the squared length of the
vector from `p` to `q`, that is, the squared distance between the two points.

### Step 3: the algebraic laws

Three small lemmas record how the dot product behaves. They are proved by
unfolding the definitions and doing ordinary algebra with the tactic `ring`,
which proves polynomial identities over the real numbers:

```lean
theorem dot_comm (u v : Vec2) : u.dot v = v.dot u
theorem dot_add_left (u v w : Vec2) : (u.add v).dot w = u.dot w + v.dot w
theorem dot_add_right (u v w : Vec2) : u.dot (v.add w) = u.dot v + u.dot w
```

`ring` does not guess: it puts both sides of the goal into a canonical form as
polynomials and then checks that the two forms are identical. If they are not,
it fails. That is why a proof that ends in `ring` is trustworthy as long as the
statement is the one you meant.

### Step 4: expanding a squared difference

The heart of the proof is this identity. For any two vectors `u` and `v`:

```lean
theorem normSq_sub (u v : Vec2) :
    (u.sub v).normSq = u.normSq + v.normSq - 2 * u.dot v := by
  simp only [normSq, dot, sub]
  ring
```

In geometric language, with `| |` for length and `·` for the dot product:

```
|u - v|^2 = (u - v) · (u - v)
          = u·u - u·v - v·u + v·v
          = |u|^2 + |v|^2 - 2 (u·v)
```

because `u·v = v·u`. The two cross terms, both equal to `u·v`, combine into
twice the dot product. This is exactly the computation a high-school student
does when expanding `(a - b)^2 = a^2 - 2ab + b^2`, done once for two
coordinates.

`simp only [normSq, dot, sub]` replaces each of the three defined names by its
definition, and nothing else (`only` keeps `simp` from doing anything clever
that we did not ask for). Then `ring` closes the goal.

### Step 5: the side `BC` is the difference of the two other sides

```lean
theorem sub_sub (A B C : Vec2) : C.sub B = (C.sub A).sub (B.sub A)
```

Read `C.sub B` as the arrow from `B` to `C`, and the right hand side as "go
from `B` to `A`, then from `A` to `C`". Walking along those two arrows brings
you from `B` to `C` all the same, so the vectors are equal. In coordinates this
is just `Cx - Bx = (Cx - Ax) - (Bx - Ax)`, and the proof says so:

```lean
  ext <;> simp only [sub] <;> ring
```

`ext` splits the goal into the two coordinate equations, `<;>` applies the
following tactic to every goal that is produced, and `ring` finishes each one.

### Step 6: the theorem

```lean
theorem pythagoras (A B C : Vec2) (h : (B.sub A).dot (C.sub A) = 0) :
    distSq B C = distSq A B + distSq A C := by
  have hsub : C.sub B = (C.sub A).sub (B.sub A) := Vec2.sub_sub A B C
  have hexp : (C.sub B).normSq
      = (C.sub A).normSq + (B.sub A).normSq - 2 * (C.sub A).dot (B.sub A) := by
    rw [hsub, normSq_sub]
  have hzero : (C.sub A).dot (B.sub A) = 0 := by
    rw [dot_comm, h]
  simp only [distSq]
  rw [hexp, hzero, mul_zero, sub_zero, add_comm]
```

Line by line, in words:

1. `hsub` writes the side `BC` as `(C - A) - (B - A)`, by Step 5.
2. `hexp` applies Step 4 to those two vectors, so
   `|BC|^2 = |AC|^2 + |AB|^2 - 2 (AC · AB)`.
3. `hzero` uses the hypothesis `h`, which says the angle at `A` is right. The
   dot product is symmetric (`dot_comm`), so `(C - A) · (B - A) = 0` as well.
4. `simp only [distSq]` unfolds the squared distances into squared lengths of
   the side vectors, and then the final `rw` substitutes the three facts:
   the expansion, the vanishing cross term, and finally `add_comm` to put the
   two squares in the order the statement asks for.

`have` introduces an intermediate fact with a name, which is how a Lean proof
builds up a human-style argument. `rw [h1, h2]` replaces the left-hand side of
each cited equality by its right-hand side, so the sequence of rewrites is the
same as the sequence of algebraic substitutions in a written proof.

The last line of a proof does not need to be a named lemma: `rw` leaves the
goal `X = X`, and Lean accepts it.

### Step 7: the converse

```lean
theorem pythagoras_converse (A B C : Vec2)
    (h : distSq B C = distSq A B + distSq A C) :
    (B.sub A).dot (C.sub A) = 0
```

The same expansion runs backwards. If the squares add up, then
`|BC|^2 = |AB|^2 + |AC|^2 - 2 (AC · AB)` and also `|BC|^2 = |AB|^2 + |AC|^2`,
so `2 (AC · AB) = 0`, and since `2` is not zero, `AC · AB = 0`. In Lean:

```lean
    calc (B.sub A).normSq + (C.sub A).normSq
        = distSq A B + distSq A C := rfl
      _ = distSq B C := h.symm
      _ = (C.sub A).normSq + (B.sub A).normSq - 2 * (C.sub A).dot (B.sub A) := hexp
      _ = (B.sub A).normSq + (C.sub A).normSq - 2 * (C.sub A).dot (B.sub A) := by
            rw [add_comm (C.sub A).normSq (B.sub A).normSq]
    exact sub_eq_self.mp hsq.symm
```

`calc` is a chain of equalities, exactly like a calculation on paper, where
`_` refers to the previous line. `sub_eq_self` is the library fact
`a - b = a` if and only if `b = 0`, and `mul_eq_zero` says a product is zero
only when one of the factors is.

### Step 8: two examples

```lean
theorem pythagoras_axes (a b : ℝ) :
    distSq (Vec2.mk 0 0) (Vec2.mk a 0) + distSq (Vec2.mk 0 0) (Vec2.mk 0 b)
      = distSq (Vec2.mk a 0) (Vec2.mk 0 b)

example : distSq (Vec2.mk 3 0) (Vec2.mk 0 4) = 25
```

The first is the familiar picture: the legs `a` and `b` lie on the coordinate
axes, and the hypotenuse squared is `a^2 + b^2`. The second is the 3-4-5
triangle, where the same statement evaluates to `9 + 16 = 25`. `example` is a
theorem without a name, used here as a sanity check.

## What this proof does not do

* It works with squared lengths. Recovering the usual statement about the
  lengths themselves needs one more step, taking square roots with
  `Real.sqrt`, and proving that the square of a square root is the original
  number because the number is nonnegative. The squared form is the standard
  way to state the theorem in a proof assistant, and it is exactly what the
  coordinate computation gives.
* It is the plane, not an arbitrary inner product space. The same argument,
  with `u · v` replaced by an inner product and the coordinates by abstract
  vectors, works in any real inner product space; Mathlib has that version too,
  but this file deliberately expands the coordinate case so that the reader can
  see every step.
* It does not prove that the real numbers exist or have the properties used
  (`ring` uses the field axioms of `ℝ`, which Mathlib constructs and proves
  from its own foundations). The audit above shows that this file adds no axiom
  of its own.

## License

MIT. See `LICENSE`.
