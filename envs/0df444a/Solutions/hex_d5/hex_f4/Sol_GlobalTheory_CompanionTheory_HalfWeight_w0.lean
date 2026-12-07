-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.w0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:47.850318+00:00
-- url     : https://prove2.me/submissions/29860e3f-675e-4db2-88d2-1ba53b89b2b7

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f6.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnPhi
import Theorems.hex_e3.hex_17.Thm_GlobalTheory_CompanionTheory_HalfWeight_maj_nonneg
import Theorems.hex_51.hex_62.Thm_GlobalTheory_CompanionTheory_HalfWeight_integrable_KK
import Theorems.hex_42.hex_20.Thm_GlobalTheory_CompanionTheory_HalfWeight_differentiableOn_Phi
import Theorems.hex_60.hex_d5.Thm_GlobalTheory_CompanionTheory_HalfWeight_continuous_Phi
import Theorems.hex_01.hex_f1.Thm_GlobalTheory_CompanionTheory_HalfWeight_norm_Phi_le
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution : W0 := by
  intro a b
  refine ⟨fun ξ => differentiableOn_Phi a b ξ, fun s hs => ?_, fun δ B hδ => ?_⟩
  · have hs' : 1 - a - b < s.re := hs
    have h : 1 < s.re + a + b := by linarith
    exact ⟨integrable_KK a b h, continuous_Phi a b h⟩
  · have hC : 0 ≤ ∫ t, maj (1 + δ) t := integral_nonneg fun t => maj_nonneg _ t
    refine ⟨∫ t, maj (1 + δ) t, fun s ξ h1 _ => ?_⟩
    refine (norm_Phi_le a b (σ := 1 + δ) (by linarith) (by linarith) ξ).trans ?_
    refine le_mul_of_one_le_right hC ?_
    exact Real.one_le_exp (by positivity)
end GlobalTheory.CompanionTheory.HalfWeight
