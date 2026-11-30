-- Prove2me | solution 1 for LogSobolev.entropy_sq_abs_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:49.767168+00:00
-- url     : https://prove2.me/submissions/214269c9-162e-4c07-9812-53e0cd965467

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Theorems.hex_5f.hex_3e.Thm_LogSobolev_entropy_sq_normalized
import Theorems.hex_9c.hex_37.Thm_LogSobolev_log_sq_eq_two_mul_log_abs

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_norm : ∫ ω, (f ω)^2 ∂μ = 1)
    (hf_pos : ∀ᵐ ω ∂μ, f ω ≠ 0) :
    entropy μ (f · ^2) = 2 * ∫ ω, (f ω)^2 * log |f ω| ∂μ := by
  rw [entropy_sq_normalized hf_norm]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf_pos] with ω hω
  rw [log_sq_eq_two_mul_log_abs hω]
  ring
end LogSobolev
