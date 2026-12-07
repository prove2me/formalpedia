-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unfolding.hasSum_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:20.106163+00:00
-- url     : https://prove2.me/submissions/a7a4389a-fa59-4e76-ab70-de671c2c3990

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_08.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentsTransferOneOne
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory CongruenceSubgroup Filter Topology ModularGroup
open scoped MatrixGroups ModularForm Modular ENNReal
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unfolding
variable {L : ℕ}
namespace GlobalTheory.CompanionTheory.Unfolding
theorem _root_.solution {β : ℍ → ℝ} (hβ : IsWt L β) (z : ℍ) :
    HasSum (fun γ : Gamma0 L => β (((γ⁻¹ : Gamma0 L) : SL(2, ℤ)) • z)) 2 :=
  (Equiv.inv (Gamma0 L)).hasSum_iff.2 (hβ.2.2 z)
end GlobalTheory.CompanionTheory.Unfolding
