-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.Kf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:15.550779+00:00
-- url     : https://prove2.me/submissions/8f9725cf-ecbf-4227-93c5-e1ee1eb8d3eb

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
import Theorems.hex_f1.hex_d5.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_poly_mul_gaussian_le_const
import Theorems.hex_7c.hex_92.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Kf_nonneg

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
theorem _root_.solution (w : ℂ) : Kf w ≤ 216 := by
  have h := poly_mul_gaussian_le_const ‖w‖ (norm_nonneg w)
  have h1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg w])
  have h0 := Kf_nonneg w
  unfold Kf at *
  nlinarith
end GlobalTheory.CompanionTheory.ParsC.GaussB
