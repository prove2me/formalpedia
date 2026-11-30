-- Prove2me | Theorems.hex_29.hex_55.Thm_LogSobolev_entropy_nonneg_sub_integral_of_exp_constraint
-- name    : LogSobolev.entropy_nonneg_sub_integral_of_exp_constraint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:15.978221+00:00
-- url     : https://prove2.me/theorems/2955940e-7e85-5669-886d-39c989e8d422
-- title:
--   Log Sobolev: entropy nonneg sub integral of exp constraint
-- statement:
--   Auxiliary lemma: The entropy bound from the tilted measure identity.
--       This is the core technical lemma establishing Ent(Y) - E[uY] ≥ 0
--       when U : Ω → EReal satisfies E[e^U] = 1 and U = u on {Y > 0}.
--
--       Mathematical proof: Ent(Y) - E[uY] = Ent_{e^U·P}[Y·e^{-u}] ≥ 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L460-L603
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L460-L603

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

theorem LogSobolev.entropy_nonneg_sub_integral_of_exp_constraint [IsProbabilityMeasure μ]
    {Y : Ω → ℝ}
    (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * log (Y ω)) μ)
    {U : Ω → EReal} (hU_meas : Measurable U)
    (hU_exp_int : expIntegralEReal μ U = 1)
    {u : Ω → ℝ} (_hu_meas : Measurable u)
    (hU_eq_u : ∀ᵐ ω ∂μ, 0 < Y ω → U ω = (u ω : EReal))
    (hUY_int : Integrable (fun ω => u ω * Y ω) μ) :
    0 ≤ entropy μ Y - ∫ ω, u ω * Y ω ∂μ := by sorry
