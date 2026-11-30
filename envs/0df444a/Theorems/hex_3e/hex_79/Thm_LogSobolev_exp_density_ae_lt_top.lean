-- Prove2me | Theorems.hex_3e.hex_79.Thm_LogSobolev_exp_density_ae_lt_top
-- name    : LogSobolev.exp_density_ae_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:15.460476+00:00
-- url     : https://prove2.me/theorems/3e79d376-e77d-5583-a1e3-fbabd62cbaa0
-- title:
--   Log Sobolev: exp density ae lt top
-- statement:
--   The density (U ω).exp is a.e. finite when ∫⁻ (U ω).exp dμ < ∞
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L449-L453
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L449-L453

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

theorem LogSobolev.exp_density_ae_lt_top {U : Ω → EReal} (hU_meas : Measurable U)
    (hU_exp_int : expIntegralEReal μ U ≠ ⊤) :
    ∀ᵐ ω ∂μ, (U ω).exp < ⊤ := by sorry
