-- Prove2me | Theorems.hex_12.hex_12.Thm_LogSobolev_entropy_sub_eq_entropy_expMeasure
-- name    : LogSobolev.entropy_sub_eq_entropy_expMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:08.12873+00:00
-- url     : https://prove2.me/theorems/1212c9bb-b291-5cad-bbd1-6d40e8550dd0
-- title:
--   Log Sobolev: entropy sub eq entropy exp Measure
-- statement:
--   The key identity relating entropy under original and changed measures.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L263-L298
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L263-L298

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.entropy_sub_eq_entropy_expMeasure [IsProbabilityMeasure μ]
    (U Y : Ω → ℝ) (hU_meas : Measurable U) (_hY_meas : Measurable Y)
    (_hU_exp_int : ∫ ω, exp (U ω) ∂μ = 1)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hUY_int : Integrable (fun ω => U ω * Y ω) μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    entropy μ Y - ∫ ω, U ω * Y ω ∂μ =
    entropy (expMeasure μ U) (fun ω => Y ω * exp (-U ω)) := by sorry
