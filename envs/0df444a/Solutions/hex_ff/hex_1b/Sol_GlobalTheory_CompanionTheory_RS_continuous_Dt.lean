-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.continuous_Dt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:36:15.834717+00:00
-- url     : https://prove2.me/submissions/f6b5de7f-b1a9-4da2-b1bd-4f3440acdfa7

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det
import Theorems.hex_e4.hex_d2.Thm_GroundTheory_Global_IdeleClassGroup_continuous_ideleModule
import Theorems.hex_90.hex_56.Thm_GroundTheory_Global_IdeleGroup_continuous_ideleModule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RS
theorem _root_.solution : Continuous Dt := by
  show Continuous fun g : G2 =>
    ((GroundTheory.Global.IdeleGroup.ideleModule ℚ (GeneralLinearGroup.det g) : {r : ℝ // 0 < r}) : ℝ)
  exact continuous_subtype_val.comp
    (GroundTheory.Global.IdeleGroup.continuous_ideleModule.comp Matrix.GeneralLinearGroup.continuous_det)
end GlobalTheory.CompanionTheory.RS
