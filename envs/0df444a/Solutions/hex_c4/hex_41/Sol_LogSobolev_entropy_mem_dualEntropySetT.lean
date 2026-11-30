-- Prove2me | solution 1 for LogSobolev.entropy_mem_dualEntropySetT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:03:17.330555+00:00
-- url     : https://prove2.me/submissions/8b995f16-0e3a-41ce-97a9-b59e51a3030f

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_28.hex_b5.Thm_LogSobolev_integralYLogT_of_pos_on_Y
attribute [local simp] LogSobolev.logExtendedReal_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ) (hY_mean_pos : 0 < ∫ ω, Y ω ∂μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ) :
    (entropy μ Y : EReal) ∈ dualEntropySetT μ Y := by
  -- Take T = Y
  refine ⟨Y, hY_meas, hY_nn, hY_int, hY_mean_pos, ?_⟩
  -- Y > 0 on {Y > 0} trivially
  have hY_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < Y ω := Eventually.of_forall (fun _ h => h)
  rw [integralYLogT_of_pos_on_Y Y Y hY_pos_on_Y]
  -- The integral equals entropy
  unfold entropy
  -- Show ∫ Y(log Y - log E[Y]) = ∫ Y log Y - E[Y] log E[Y]
  have h_eq : ∀ᵐ ω ∂μ, Y ω * (Real.log (Y ω) - Real.log (∫ ω', Y ω' ∂μ)) =
      Y ω * Real.log (Y ω) - Real.log (∫ ω', Y ω' ∂μ) * Y ω := by
    filter_upwards with ω
    ring
  have h_const_int : Integrable (fun ω => Real.log (∫ ω', Y ω' ∂μ) * Y ω) μ :=
    hY_int.const_mul _
  have h_integral : ∫ ω, Y ω * (Real.log (Y ω) - Real.log (∫ ω', Y ω' ∂μ)) ∂μ =
      ∫ ω, Y ω * Real.log (Y ω) ∂μ - (∫ ω, Y ω ∂μ) * Real.log (∫ ω', Y ω' ∂μ) := by
    rw [integral_congr_ae h_eq]
    rw [integral_sub hY_log_int h_const_int]
    have h_const : ∫ ω, Real.log (∫ ω', Y ω' ∂μ) * Y ω ∂μ = Real.log (∫ ω', Y ω' ∂μ) * ∫ ω, Y ω ∂μ := by
      rw [← integral_const_mul]
    rw [h_const]
    ring
  simp only [EReal.coe_sub, EReal.coe_mul]
  rw [h_integral]
  simp only [EReal.coe_sub, EReal.coe_mul]
end LogSobolev
