-- Prove2me | solution 1 for LogSobolev.entropy_ge_integral_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:57.681099+00:00
-- url     : https://prove2.me/submissions/1a9bb2f0-d336-41a4-85e8-7ec02f2284f3

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Theorems.hex_bc.hex_ef.Thm_LogSobolev_dualEntropySetT_le_entropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace LogSobolev
theorem _root_.solution [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_nn : 0 ≤ᵐ[μ] Y)
    (hY_int : Integrable Y μ)
    (hY_log_int : Integrable (fun ω => Y ω * Real.log (Y ω)) μ)
    (T : Ω → ℝ) (hT_meas : Measurable T)
    (hT_nn : 0 ≤ᵐ[μ] T)
    (hT_int : Integrable T μ)
    (hT_mean_pos : 0 < ∫ ω, T ω ∂μ) :
    integralYLogT μ Y T ≤ (entropy μ Y : EReal) :=
  dualEntropySetT_le_entropy Y hY_meas hY_nn hY_int hY_log_int
    (integralYLogT μ Y T) ⟨T, hT_meas, hT_nn, hT_int, hT_mean_pos, rfl⟩
end LogSobolev
