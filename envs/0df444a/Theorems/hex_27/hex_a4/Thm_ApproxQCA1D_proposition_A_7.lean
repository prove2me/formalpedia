-- Prove2me | Theorems.hex_27.hex_a4.Thm_ApproxQCA1D_proposition_A_7
-- name    : ApproxQCA1D.proposition_A_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:33.770691+00:00
-- url     : https://prove2.me/theorems/27a48423-626f-5e7d-8cd9-daa04d2edd68
-- title:
--   Proposition A.7 — almost-unitaries are close to their unitary polar part
-- statement:
--   Let $B$ be a unital finite-dimensional C\*-algebra and let $x\in B$ satisfy
--   $$\|x^*x-I\|\le\varepsilon<\tfrac12 .$$
--   Then $x^*x$ is invertible, the polar part $u:=x(x^*x)^{-1/2}$ is a unitary in $B$, and
--   $$\|x-u\|\le2\varepsilon .$$
--
--   This is the basic rounding step from approximately unitary to exactly unitary elements, used in Proposition A.8.
--
--   Differences from the source:
--   - encoding: (x*x)^{-1/2} in a finite-dimensional C*-algebra → the continuous functional calculus real power (star x * x) ^ (-(1/2 : ℝ)), B a CStarAlgebra with its star order; reason: Lean convention; same element for the positive invertible x*x
-- source:
--   D. Ranard, M. Walter, F. Witteveen, Approximate QCAs in one dimension using approximate algebras, arXiv:2603.08702v1, p. 17, Proposition A.7 (Eq. (A.3))

import Mathlib

namespace ApproxQCA1D

/-- Proposition A.7 (arXiv:2603.08702v1, p. 17). Let `B` be a unital finite-dimensional
C*-algebra and `x ∈ B` with `‖x* x - I‖ ≤ ε < 1/2`. Then `x* x` is invertible, the polar part
`u = x (x* x)^{-1/2}` is a unitary of `B`, and `‖x - u‖ ≤ 2ε`. -/
theorem proposition_A_7 {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [FiniteDimensional ℂ B] (x : B) (ε : ℝ) (hx : ‖star x * x - 1‖ ≤ ε) (hε : ε < 1 / 2) :
    IsUnit (star x * x) ∧
      x * (star x * x) ^ (-(1 / 2 : ℝ)) ∈ unitary B ∧
      ‖x - x * (star x * x) ^ (-(1 / 2 : ℝ))‖ ≤ 2 * ε := by sorry

end ApproxQCA1D
