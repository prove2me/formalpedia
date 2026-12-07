-- Prove2me | Theorems.hex_44.hex_79.Thm_GlobalTheory_T_integral_sq_le_sum_lintegral_enorm_sq_of_pointwise
-- name    : GlobalTheory.T.integral_sq_le_sum_lintegral_enorm_sq_of_pointwise
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:08:50.226685+00:00
-- url     : https://prove2.me/theorems/4479d19d-8a49-5e8d-b0b9-bcd61305c153
-- title:
--   T: integral sq le sum lintegral enorm sq of pointwise
-- statement:
--   The T construction uses the integral sq le sum lintegral enorm sq of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSqLeSumLintegralEnormSqOfPointwiseStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSqLeSumLintegralEnormSqOfPointwiseStatement.lean#L11-L15

import Mathlib
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSqLeSumLintegralEnormSqOfPointwise
import Mathlib
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_a4.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSqLeSumLintegralEnormSqOfPointwiseStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_sq_le_sum_lintegral_enorm_sq_of_pointwise : ∀ (E : Type) [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] (μ : MeasureTheory.Measure E)
    (ι : Type) [Fintype ι] (f : E → ℝ) (g : ι → E → ℂ) (C : ℝ), (∀ a, Continuous (g a)) →
    (∀ x, f x ^ 2 ≤ C * ∑ a, ‖g a x‖ ^ 2) →
    ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) ≤ ENNReal.ofReal C * ∑ a, ∫⁻ x, ‖g a x‖ₑ ^ 2 ∂μ := by sorry
