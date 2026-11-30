-- Prove2me | solution 1 for GlobalTheory.T.etaleNbhdLocalRingTransitionMap_isLocalHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:48:30.328677+00:00
-- url     : https://prove2.me/submissions/7f2845e9-21c4-4fa4-8535-fa59240cd127

import Mathlib
import Definitions.hex_d1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingTransitionMapIsLocalHomInjecti
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ef.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingTransitionMapIsLocalHomInjectiStatement
import Theorems.hex_23.hex_e7.Thm_GlobalTheory_Henselisation_EtNbhd_trans_isLocalHom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i j : EtNbhd R) (h : i ≤ j), IsLocalHom (EtNbhd.trans h) ∧ Function.Injective (EtNbhd.trans h) := by
  first | exact @GlobalTheory.Henselisation.EtNbhd.trans_isLocalHom_injective | exact GlobalTheory.Henselisation.EtNbhd.trans_isLocalHom_injective | (intros; apply GlobalTheory.Henselisation.EtNbhd.trans_isLocalHom_injective <;> assumption)
end _root_.GlobalTheory.T
