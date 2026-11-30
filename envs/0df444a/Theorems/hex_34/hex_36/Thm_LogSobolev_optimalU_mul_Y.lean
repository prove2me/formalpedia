-- Prove2me | Theorems.hex_34.hex_36.Thm_LogSobolev_optimalU_mul_Y
-- name    : LogSobolev.optimalU_mul_Y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:14.31921+00:00
-- url     : https://prove2.me/theorems/34360ea2-b2c1-5d12-838e-8ab32f824d86
-- title:
--   Log Sobolev: optimal U mul Y
-- statement:
--   The product (optimalU Y mean) * Y equals (log Y - log mean) * Y when Y > 0,
--       and equals 0 when Y = 0. Note: When Y < 0, this equals ⊤, but we only use this
--       lemma when Y ≥ 0 a.e.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L141-L151
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L141-L151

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
omit [MeasurableSpace Ω]

theorem LogSobolev.optimalU_mul_Y (Y : Ω → ℝ) (mean : ℝ) (hY_nn : 0 ≤ Y) (ω : Ω) :
    (optimalU Y mean ω) * (Y ω : EReal) =
    if 0 < Y ω then ((log (Y ω) - log mean) * Y ω : ℝ) else 0 := by sorry
