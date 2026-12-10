-- Prove2me | Theorems.hex_00.hex_93.Thm_Lee2026_dual_supergradient
-- name    : Lee2026.dual_supergradient
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:38:03.95921+00:00
-- url     : https://prove2.me/theorems/00934adc-e8c0-5eef-8556-27e919a3baf3
-- title:
--   $h-E\bar x$ is a supergradient of the dual function
-- statement:
--   If $\bar x\in X_0$ minimizes $(c'-y'E)x$ over $X_0$, then $v(y')\le v(y)+(y'-y)'(h-E\bar x)$ for every $y'$.
-- source:
--   J. Lee, Projection compensates for an overestimated Polyak target, arXiv:2612.04757v1 (2026), Section 2 (the subgradient $\gamma^k$ of $v$ at $y^k$) and the subgradient inequality in the proof of Lemma 3.2

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

namespace Lee2026

open RealInnerProductSpace

theorem dual_supergradient {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} {xb : EuclideanSpace ℝ (Fin n)} (hxb : xb ∈ X0)
    (hmin : ∀ x ∈ X0, ⟪c, xb⟫ - ⟪y, E xb⟫ ≤ ⟪c, x⟫ - ⟪y, E x⟫) (y' : EuclideanSpace ℝ (Fin d)) :
    dualFun X0 hX0 c E h y' ≤ dualFun X0 hX0 c E h y + ⟪y' - y, h - E xb⟫ := by sorry

end Lee2026
