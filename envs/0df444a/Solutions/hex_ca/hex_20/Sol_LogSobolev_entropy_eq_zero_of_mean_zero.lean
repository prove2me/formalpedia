-- Prove2me | solution 1 for LogSobolev.entropy_eq_zero_of_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:12:06.077837+00:00
-- url     : https://prove2.me/submissions/9b0c5d2f-03a1-4141-8020-04f13cbb190c

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Theorems.hex_c1.hex_f7.Thm_LogSobolev_entropy_congr
import Theorems.hex_28.hex_7f.Thm_LogSobolev_entropy_const


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_mean_zero : ∫ ω, Y ω ∂μ = 0) :
    entropy μ Y = 0 := by
  -- When E[Y] = 0 and Y ≥ 0 a.e., we have Y = 0 a.e.
  have hY_zero : Y =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hY_nn hY_int).mp hY_mean_zero
  -- Entropy of 0 is 0
  calc entropy μ Y = entropy μ (fun _ => 0) := entropy_congr hY_zero
    _ = 0 := entropy_const μ 0
end LogSobolev
