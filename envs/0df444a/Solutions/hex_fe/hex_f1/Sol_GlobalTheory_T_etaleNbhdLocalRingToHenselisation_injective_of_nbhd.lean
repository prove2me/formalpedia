-- Prove2me | solution 1 for GlobalTheory.T.etaleNbhdLocalRingToHenselisation_injective_of_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:01:55.080836+00:00
-- url     : https://prove2.me/submissions/e1283b7e-39fb-4676-9ee8-d42780a58e75

import Mathlib
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationInjectiveOfNbhd
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_97.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationInjectiveOfNbhdStatement
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_Henselisation_Hens_of_injective_of_nbhd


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R), Function.Injective (Hens.of i) := by
  first | exact @GlobalTheory.Henselisation.Hens.of_injective_of_nbhd | exact GlobalTheory.Henselisation.Hens.of_injective_of_nbhd | (intros; apply GlobalTheory.Henselisation.Hens.of_injective_of_nbhd <;> assumption)
end _root_.GlobalTheory.T
