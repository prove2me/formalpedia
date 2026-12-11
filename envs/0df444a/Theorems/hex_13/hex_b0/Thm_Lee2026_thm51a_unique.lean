-- Prove2me | Theorems.hex_13.hex_b0.Thm_Lee2026_thm51a_unique
-- name    : Lee2026.thm51a_unique
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:38:43.252743+00:00
-- url     : https://prove2.me/theorems/13b03f8c-5d0b-5400-bae3-e7c068c324f9
-- title:
--   Theorem 5.1(a): uniqueness when $\hat u(y)\in R$
-- statement:
--   Under the hypotheses of Theorem 5.1(a), if moreover $\hat u(y)\in R$, every optimal solution of $Q$ (a minimizer of $c'x$ over $\{x\in\operatorname{conv}X_0:Ex\ge h\}$) equals $\bar x$.
-- source:
--   J. Lee, Projection compensates for an overestimated Polyak target, arXiv:2612.04757v1 (2026), Theorem 5.1(a), last sentence

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

namespace Lee2026

open RealInnerProductSpace

theorem thm51a_unique {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    {xb : EuclideanSpace ℝ (Fin n)} (hxb : xb ∈ X0) (hfeas : Feasible E h xb) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ orthant d)
    (hval : dualFun X0 hX0 c E h (slackZero (h - E xb) y) = ⟪c, xb⟫)
    (hR : slackZero (h - E xb) y ∈ regionR X0 c E xb) :
    ∀ x ∈ convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))), Feasible E h x →
      (∀ x' ∈ convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))), Feasible E h x' → ⟪c, x⟫ ≤ ⟪c, x'⟫) → x = xb := by sorry

end Lee2026
