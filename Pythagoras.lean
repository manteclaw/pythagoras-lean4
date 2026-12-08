/-
# Pythagoras' theorem in Lean 4

Entry for TaskMarket task TSK-493X525V: "Prove the Pythagorean theorem in
Lean 4, and explain it for humans".

Versions: Lean 4.36.0, Mathlib v4.36.0.
Check it with: `lake build` (after `lake exe cache get`), or directly with
`lake env lean Pythagoras.lean`.

The file proves the theorem twice over, from first principles each time:

* `pythagoras`: the vector form: in any real inner product space, if two
  vectors are orthogonal (perpendicular), then the squared length of their
  sum is the sum of their squared lengths. The proof expands the inner
  product `⟪x + y, x + y⟫` into four terms by hand; it does not quote
  Mathlib's own Pythagoras lemma.
* `pythagoras_dist`: the schoolbook form: for three points `p q r` with a
  right angle at `p`, `dist q r ^ 2 = dist p q ^ 2 + dist p r ^ 2`, where
  `dist q r` is the hypotenuse.
* `pythagoras_euclidean_plane`: the same statement specialized to points
  of the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.

`#print axioms` at the bottom shows the proofs depend only on the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
no `sorry`, no extra axioms.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped InnerProductSpace

/-- **Pythagoras' theorem** (vector form).

Let `x` and `y` be vectors in a real inner product space. The hypothesis
`h : ⟪x, y⟫_ℝ = 0` says the two vectors are *orthogonal*: in an inner
product space, "perpendicular" is defined by the inner product being
zero. The vector `x + y` is then the hypotenuse of the right triangle
with legs `x` and `y`, and the theorem says its squared length is the
sum of the squared lengths of the legs. -/
theorem pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (h : ⟪x, y⟫_ℝ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  -- Fact used repeatedly: the squared norm of a vector is its inner
  -- product with itself, `‖z‖ ^ 2 = ⟪z, z⟫_ℝ`.
  have norm_sq (z : E) : ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
  -- Step 1: expand `⟪x + y, x + y⟫` into four terms. The inner product is
  -- additive in each argument separately (`inner_add_left`,
  -- `inner_add_right`), so this is the same FOIL expansion as
  -- `(a + b)(a + b) = a*a + a*b + b*a + b*b` in school algebra.
  have expand : ⟪x + y, x + y⟫_ℝ
      = ⟪x, x⟫_ℝ + ⟪x, y⟫_ℝ + ⟪y, x⟫_ℝ + ⟪y, y⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right]
    ring
  -- Step 2: the second cross term vanishes too. Over the reals the inner
  -- product is symmetric (`real_inner_comm`), so `⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ = 0`.
  have cross : ⟪y, x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact h
  -- Step 3: assemble. Rewrite the goal as an inner product, expand, kill
  -- the two cross terms with `h` and `cross`, and turn the two surviving
  -- terms back into squared norms.
  calc ‖x + y‖ ^ 2 = ⟪x + y, x + y⟫_ℝ := norm_sq _
    _ = ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ := by
        rw [expand, h, cross]
        ring
    _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by rw [norm_sq, norm_sq]

/-- **Pythagoras' theorem** (right triangle form).

Let `p`, `q`, `r` be points of a real inner product space (read them as
points of the plane, if you like). The hypothesis
`h : ⟪q - p, r - p⟫_ℝ = 0` says the two sides meeting at `p` are
perpendicular: there is a right angle at `p`. Then the side opposite the
right angle, from `q` to `r`, is the hypotenuse, and

`dist q r ^ 2 = dist p q ^ 2 + dist p r ^ 2`. -/
theorem pythagoras_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q r : E) (h : ⟪q - p, r - p⟫_ℝ = 0) :
    dist q r ^ 2 = dist p q ^ 2 + dist p r ^ 2 := by
  -- The hypotenuse vector `q - r` is the sum of the leg vector `q - p`
  -- and the reversed leg vector `-(r - p)`: walk from `q` back to `p`,
  -- then out to `r`. The two summands are still orthogonal, because
  -- negating one side of an inner product only negates its value, and
  -- `-0 = 0`.
  have h' : ⟪q - p, -(r - p)⟫_ℝ = 0 := by
    rw [inner_neg_right, h, neg_zero]
  have hqr : q - r = (q - p) + (-(r - p)) := by abel
  -- Distances are norms of difference vectors (`dist_eq_norm`), and the
  -- distance from `p` to `q` is the length of the leg vector `q - p`
  -- (the norm does not see the direction, `norm_sub_rev`).
  have e1 : dist q r = ‖(q - p) + (-(r - p))‖ := by rw [dist_eq_norm, hqr]
  have e2 : dist p q = ‖q - p‖ := by rw [dist_eq_norm, norm_sub_rev]
  have e3 : dist p r = ‖r - p‖ := by rw [dist_eq_norm, norm_sub_rev]
  rw [e1, e2, e3, ← norm_neg (r - p)]
  exact pythagoras _ _ h'

/-- **Pythagoras' theorem in the Euclidean plane.**

The statement above, specialized to points `P`, `Q`, `R` of the ordinary
Euclidean plane `EuclideanSpace ℝ (Fin 2)`: if the angle at `P` is a
right angle, then the squared distance from `Q` to `R` (the hypotenuse)
equals the sum of the squared distances from `P` to `Q` and from `P`
to `R` (the legs). -/
theorem pythagoras_euclidean_plane (P Q R : EuclideanSpace ℝ (Fin 2))
    (h : ⟪Q - P, R - P⟫_ℝ = 0) :
    dist Q R ^ 2 = dist P Q ^ 2 + dist P R ^ 2 :=
  pythagoras_dist P Q R h

-- The proofs above use only Lean's three standard axioms.
#print axioms pythagoras
#print axioms pythagoras_dist
#print axioms pythagoras_euclidean_plane
