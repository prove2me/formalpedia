-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.Ks_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:27:47.26287+00:00
-- url     : https://prove2.me/submissions/9ad9a253-7c6e-40d7-8625-8ad907939da2

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv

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
theorem _root_.solution (ε : ℝ) (hε : 0 < ε) (v : ℂ) :
    ∫ w : ℂ, Kf (ε • (w - v)) = (ε ^ 2)⁻¹ * ∫ w, Kf w := by
  have h1 := integral_sub_right_eq_self (μ := (volume : Measure ℂ)) (fun u : ℂ => Kf (ε • u)) v
  rw [h1, Measure.integral_comp_smul volume Kf ε, Complex.finrank_real_complex, smul_eq_mul,
    abs_of_pos (by positivity)]
end GlobalTheory.CompanionTheory.ParsC.GaussB
