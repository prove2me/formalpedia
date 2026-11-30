-- Prove2me | solution 1 for LogSobolev.integral_expMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:29:25.178072+00:00
-- url     : https://prove2.me/submissions/6e463ddc-befe-4d7a-849a-32c290c78262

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
namespace LogSobolev
theorem _root_.solution (U f : Ω → ℝ) (hU_meas : Measurable U) :
    ∫ ω, f ω ∂(expMeasure μ U) = ∫ ω, f ω * exp (U ω) ∂μ := by
  simp only [expMeasure]
  have hf_meas : Measurable (fun ω => ENNReal.ofReal (exp (U ω))) :=
    hU_meas.exp.ennreal_ofReal
  have hf_lt_top : ∀ᵐ ω ∂μ, ENNReal.ofReal (exp (U ω)) < ⊤ := by
    filter_upwards with ω
    exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt_top]
  congr 1
  ext ω
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (le_of_lt (exp_pos (U ω)))]
  ring
end LogSobolev
