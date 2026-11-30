-- Prove2me | Theorems.hex_48.hex_6a.Thm_LogSobolev_integral_optimalU_mul_Y_eq_entropy
-- name    : LogSobolev.integral_optimalU_mul_Y_eq_entropy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:00.623021+00:00
-- url     : https://prove2.me/theorems/486ae4a7-6ea9-51d9-ad72-dc71e4769600
-- title:
--   Log Sobolev: integral optimal U mul Y eq entropy
-- statement:
--   E[(optimalU Y mean) * Y] = Ent(Y) when Y ≥ 0 a.e.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L189-L213
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L189-L213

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

theorem LogSobolev.integral_optimalU_mul_Y_eq_entropy [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ) :
    ∫ ω, optimalU_mul_Y_toReal Y (∫ ω', Y ω' ∂μ) ω ∂μ = entropy μ Y := by sorry
