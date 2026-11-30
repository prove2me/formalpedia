-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.monoJet_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:31:02.852955+00:00
-- url     : https://prove2.me/submissions/151ca556-e347-4389-aff2-a2a156e49f5d

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_4a.hex_d7.Thm_GlobalTheory_MomN_MahlerProd_monoJet_eq
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_MomN_MahlerProd_ddl_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution {κ : Type} [Fintype κ] (v : κ → V) {F G : V → ℂ} (hF : ContDiff ℂ ∞ F)
    (hG : ContDiff ℂ ∞ G) (m : κ →₀ ℕ) :
    monoJet v (fun z => F z + G z) m = monoJet v F m + monoJet v G m := by
  rw [monoJet_eq v (hF.add hG), monoJet_eq v hF, monoJet_eq v hG, ddl_add v hF hG]
end GlobalTheory.MomN.MahlerProd
