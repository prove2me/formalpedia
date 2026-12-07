-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.Kf_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:14.833399+00:00
-- url     : https://prove2.me/submissions/9c15aaf3-847b-4611-8409-3a15d8a69a0c

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
import Theorems.hex_f1.hex_d5.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_poly_mul_gaussian_le_const
import Theorems.hex_7c.hex_92.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Kf_nonneg
import Theorems.hex_11.hex_f0.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Kf_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB
namespace GlobalTheory.CompanionTheory.ParsC.GaussB
theorem _root_.solution : Integrable Kf := by
  have hr : ((Module.finrank ℝ ℂ : ℕ) : ℝ) < (3 : ℝ) := by
    rw [Complex.finrank_real_complex]; norm_num
  have h := (integrable_one_add_norm (E := ℂ) (μ := volume) hr).const_mul 216
  refine h.mono' Kf_cont.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (Kf_nonneg w)]
  have hp : 0 < 1 + ‖w‖ := by positivity
  rw [Real.rpow_neg hp.le]
  have e : (1 + ‖w‖) ^ (3 : ℝ) = (1 + ‖w‖) ^ 3 := by norm_cast
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have := poly_mul_gaussian_le_const ‖w‖ (norm_nonneg w)
  unfold Kf
  linarith
end GlobalTheory.CompanionTheory.ParsC.GaussB
