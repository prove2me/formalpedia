-- Prove2me | solution 1 for GlobalTheory.T.schwartz_isometry_inner_product_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:17:52.560567+00:00
-- url     : https://prove2.me/submissions/f791dc1f-587a-45ac-a052-2a6842f8fb6a

import Mathlib
import Definitions.hex_21.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzIsometryInnerProductEq
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_8b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzIsometryInnerProductEqStatement
import Theorems.hex_7f.hex_06.Thm_GlobalTheory_schwartz_L2_isometry_preserves_inner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
theorem solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (T : SchwartzMap V ℂ →ₗ[ℂ] SchwartzMap V ℂ),
    (∀ f, ∫ x, ‖T f x‖ ^ 2 ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ) →
    ∀ f g : SchwartzMap V ℂ, ∫ x, T f x * starRingEnd ℂ (T g x) ∂μ = ∫ x, f x * starRingEnd ℂ (g x) ∂μ := by
  first | exact @GlobalTheory.schwartz_L2_isometry_preserves_inner | exact GlobalTheory.schwartz_L2_isometry_preserves_inner | (intros; apply GlobalTheory.schwartz_L2_isometry_preserves_inner <;> assumption)
