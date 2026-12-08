/-
Copyright (c) 2026. Released under the MIT license as described in the file
LICENSE.

# The Pythagorean theorem, checked by Lean 4

This file gives a complete, machine checked proof of the Pythagorean theorem
for right triangles in the real plane.

The plane is modelled by the structure `Vec2`, a pair of real numbers. On it we
define the vector sum, the vector difference, the dot product `u.dot v`, the
squared length `u.normSq = u.dot u`, and the squared distance
`distSq p q` between two points. A triangle with vertices `A`, `B`, `C` has a
right angle at `A` exactly when the two side vectors `B - A` and `C - A` have
dot product zero, because the dot product of two vectors is the product of
their lengths times the cosine of the angle between them.

The proof is done by plain algebra on the coordinates, but every step is an
explicit lemma whose proof is visible, and the main theorem is not a one line
appeal to a library result.

The only imports are the real numbers and the `ring` tactic from Mathlib, so
the file checks quickly.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Pythagoras

/-! ## The plane -/

/-- A point of the real plane, stored as its two coordinates. -/
structure Vec2 where
  x : ℝ
  y : ℝ

namespace Vec2

/-- Two points are equal as soon as their two coordinates are equal. -/
@[ext]
theorem ext {u v : Vec2} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u
  cases v
  simp_all

/-- The sum of two vectors, coordinatewise. -/
def add (u v : Vec2) : Vec2 := ⟨u.x + v.x, u.y + v.y⟩

/-- The difference of two vectors, coordinatewise. This is the vector that
goes from the point `v` to the point `u`. -/
def sub (u v : Vec2) : Vec2 := ⟨u.x - v.x, u.y - v.y⟩

/-- The dot product `u · v = u.x * v.x + u.y * v.y`. -/
def dot (u v : Vec2) : ℝ := u.x * v.x + u.y * v.y

/-- The squared length of a vector, `|u| ^ 2 = u · u`. -/
def normSq (u : Vec2) : ℝ := u.x * u.x + u.y * u.y

/-- The squared distance between two points, the squared length of the vector
from `p` to `q`. -/
def distSq (p q : Vec2) : ℝ := (q.sub p).normSq

/-! ## Basic laws -/

/-- The dot product is symmetric. -/
theorem dot_comm (u v : Vec2) : u.dot v = v.dot u := by
  simp only [dot]
  rw [mul_comm u.x v.x, mul_comm u.y v.y]

/-- The dot product is additive in its first argument. -/
theorem dot_add_left (u v w : Vec2) : (u.add v).dot w = u.dot w + v.dot w := by
  simp only [dot, add]
  ring

/-- The dot product is additive in its second argument. -/
theorem dot_add_right (u v w : Vec2) : u.dot (v.add w) = u.dot v + u.dot w := by
  simp only [dot, add]
  ring

/-- The squared length of a sum. The cross terms `u · v` and `v · u` are equal
by symmetry, so they combine into `2 * (u · v)`. -/
theorem normSq_add (u v : Vec2) :
    (u.add v).normSq = u.normSq + v.normSq + 2 * u.dot v := by
  simp only [normSq, dot, add]
  ring

/-- The squared length of a difference. This is the same expansion as
`normSq_add`, with the sign of the cross term flipped. -/
theorem normSq_sub (u v : Vec2) :
    (u.sub v).normSq = u.normSq + v.normSq - 2 * u.dot v := by
  simp only [normSq, dot, sub]
  ring

/-- Going from `B` to `C` is the same as going from `B` to `A` and then from
`A` to `C`. This is the only place where the coordinates are really used. -/
theorem sub_sub (A B C : Vec2) : C.sub B = (C.sub A).sub (B.sub A) := by
  ext <;> simp only [sub] <;> ring

/-! ## The theorem -/

/-- **The Pythagorean theorem.** If the two side vectors `B - A` and `C - A`
of a triangle are orthogonal, that is if their dot product is zero, then the
square of the side `BC` is the sum of the squares of the sides `AB` and `AC`.

In symbols: `|BC| ^ 2 = |AB| ^ 2 + |AC| ^ 2`. -/
theorem pythagoras (A B C : Vec2) (h : (B.sub A).dot (C.sub A) = 0) :
    distSq B C = distSq A B + distSq A C := by
  -- Rewrite the side `BC` as the difference of the two other side vectors.
  have hsub : C.sub B = (C.sub A).sub (B.sub A) := Vec2.sub_sub A B C
  -- Expand the squared length of that difference.
  have hexp : (C.sub B).normSq
      = (C.sub A).normSq + (B.sub A).normSq - 2 * (C.sub A).dot (B.sub A) := by
    rw [hsub, normSq_sub]
  -- The cross term vanishes, by symmetry of the dot product and the hypothesis.
  have hzero : (C.sub A).dot (B.sub A) = 0 := by
    rw [dot_comm, h]
  -- Put the pieces together.
  simp only [distSq]
  rw [hexp, hzero, mul_zero, sub_zero, add_comm]

/-- **The converse.** If the square of the side `BC` equals the sum of the
squares of `AB` and `AC`, then the angle at `A` is a right angle. -/
theorem pythagoras_converse (A B C : Vec2)
    (h : distSq B C = distSq A B + distSq A C) :
    (B.sub A).dot (C.sub A) = 0 := by
  have hexp : distSq B C
      = (C.sub A).normSq + (B.sub A).normSq - 2 * (C.sub A).dot (B.sub A) := by
    have hsub : C.sub B = (C.sub A).sub (B.sub A) := Vec2.sub_sub A B C
    simp only [distSq]
    rw [hsub, normSq_sub]
  -- Compare the two expressions for the side `BC`.
  have htwo : 2 * (C.sub A).dot (B.sub A) = 0 := by
    have hsq : (B.sub A).normSq + (C.sub A).normSq
        = (B.sub A).normSq + (C.sub A).normSq - 2 * (C.sub A).dot (B.sub A) :=
      calc (B.sub A).normSq + (C.sub A).normSq
          = distSq A B + distSq A C := rfl
        _ = distSq B C := h.symm
        _ = (C.sub A).normSq + (B.sub A).normSq - 2 * (C.sub A).dot (B.sub A) := hexp
        _ = (B.sub A).normSq + (C.sub A).normSq - 2 * (C.sub A).dot (B.sub A) := by
              rw [add_comm (C.sub A).normSq (B.sub A).normSq]
    exact sub_eq_self.mp hsq.symm
  -- A product that is zero, where the first factor is `2`, forces the second
  -- factor to be zero.
  have hzero : (C.sub A).dot (B.sub A) = 0 := by
    rcases mul_eq_zero.mp htwo with h2 | h2
    · exact absurd h2 two_ne_zero
    · exact h2
  rw [dot_comm]
  exact hzero

/-! ## Examples -/

/-- A right triangle with legs of length `a` along the x axis and `b` along
the y axis has hypotenuse squared `a ^ 2 + b ^ 2`. -/
theorem pythagoras_axes (a b : ℝ) :
    distSq (Vec2.mk 0 0) (Vec2.mk a 0) + distSq (Vec2.mk 0 0) (Vec2.mk 0 b)
      = distSq (Vec2.mk a 0) (Vec2.mk 0 b) := by
  simp only [distSq, normSq, sub]
  ring

/-- The legs of this triangle are `3` and `4`, so the hypotenuse squared is
`9 + 16 = 25`. -/
example : distSq (Vec2.mk 3 0) (Vec2.mk 0 4) = 25 := by
  simp only [distSq, normSq, sub]
  ring

end Vec2
end Pythagoras
