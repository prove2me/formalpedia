-- Prove2me | Theorems.hex_3c.hex_f2.Thm_ReciprocityTheory_L2DbarEstimates_B_fderiv_moll_apply
-- name    : ReciprocityTheory.L2DbarEstimates.B.fderiv_moll_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:54:28.075916+00:00
-- url     : https://prove2.me/theorems/3cf22d4f-cfad-4b6a-b51a-179ecd5aa68d
-- title:
--   B: fderiv moll apply
-- statement:
--   The B construction uses the fderiv moll apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Mollifiers/FderivMollApply.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Mollifiers/FderivMollApply.lean#L8-L27

import Definitions.hex_52.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_Mollifiers_HasCompactSupport
import Definitions.hex_3a.hex_31.Def_ReciprocityTheory_L2DbarEstimates_Mollifiers_FderivMollApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.B
open MeasureTheory Filter Topology Set Metric
open scoped Convolution ContDiff ENNReal Pointwise

theorem ReciprocityTheory.L2DbarEstimates.B.fderiv_moll_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (K : Kernel E μ) {u : E → ℂ} (hu : LocallyIntegrable u μ)
    (x a : E) :
    fderiv ℝ (moll K u) x a = ∫ y, (fderiv ℝ K.toFun (x - y) a) • u y ∂μ := by sorry
