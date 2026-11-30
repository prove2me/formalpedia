-- Prove2me | solution 1 for GlobalTheory.T.isLocalRing_hens_and_isLocalHom_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:07:43.913467+00:00
-- url     : https://prove2.me/submissions/8cfbf06e-98d5-41dd-9539-415a4b4cc36d

import Mathlib
import Definitions.hex_1f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOf
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HensIsLocalRingAndIsLocalHomOfStatement
import Theorems.hex_c3.hex_5a.Thm_GlobalTheory_Henselisation_hens_isLocalRing_and_isLocalHom_of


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsLocalRing (Hens R) ∧ ∀ i : EtNbhd R, IsLocalHom (Hens.of i) := by
  first | exact @GlobalTheory.Henselisation.hens_isLocalRing_and_isLocalHom_of | exact GlobalTheory.Henselisation.hens_isLocalRing_and_isLocalHom_of | (intros; apply GlobalTheory.Henselisation.hens_isLocalRing_and_isLocalHom_of <;> assumption)
end _root_.GlobalTheory.T
