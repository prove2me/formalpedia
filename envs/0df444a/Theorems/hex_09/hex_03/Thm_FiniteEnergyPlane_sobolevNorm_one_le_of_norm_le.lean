-- Prove2me | Theorems.hex_09.hex_03.Thm_FiniteEnergyPlane_sobolevNorm_one_le_of_norm_le
-- name    : FiniteEnergyPlane.sobolevNorm_one_le_of_norm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T19:18:22.278146+00:00
-- url     : https://prove2.me/theorems/0903d986-d7f3-53f0-be5f-37a9c9f91440
-- title:
--   First-order Sobolev norm bounded by pointwise bounds
-- statement:
--   Let $E$ be a real normed space, $p\in[1,\infty]$ (any extended exponent), and $U\subseteq\mathbb{C}$ a measurable set of finite Lebesgue measure. For every $B\in\mathbb{R}$ there is $C\ge0$ such that every map $u:\mathbb{C}\to E$ with
--   $$\|u(z)\|\le B,\qquad \|Du(z)\|\le B\qquad(z\in U)$$
--   satisfies $\|u\|_{W^{1,p}(U)}\le C$.
--
--   Role: bounds the first-order Sobolev norm on a set of finite measure by pointwise bounds.
--
--   **Formalization Note** $\|u\|_{W^{1,p}(U)}$ is `DbarRegularity.sobolevNorm 1 p U u`, the sum of the $L^p(U)$ norms of `iteratedFDeriv ℝ j u` for $j=0,1$; $Du$ is `fderiv ℝ u`.
-- source:
--   Standard; auxiliary lemma for Hofer (1993), Section 3.3

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory
open scoped ENNReal NNReal

/-- A pointwise bound on a map and on its derivative over a measurable set of finite measure bounds its
`W^{1,p}` norm there: for every `B` there is `C` such that `‖u‖_{W^{1,p}(U)} ≤ C` for every `u` with
`‖u z‖ ≤ B` and `‖Du(z)‖ ≤ B` at all `z ∈ U`. -/
theorem sobolevNorm_one_le_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) (U : Set ℂ) (hU : MeasurableSet U) (hUf : volume U ≠ ⊤) (B : ℝ) :
    ∃ C : ℝ≥0, ∀ u : ℂ → E, (∀ z ∈ U, ‖u z‖ ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) →
      DbarRegularity.sobolevNorm 1 p U u ≤ C := by
  sorry

end FiniteEnergyPlane
