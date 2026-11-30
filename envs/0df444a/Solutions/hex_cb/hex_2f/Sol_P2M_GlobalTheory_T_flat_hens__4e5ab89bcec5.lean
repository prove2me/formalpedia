-- Prove2me | solution 1 for P2M_GlobalTheory_T_flat_hens__4e5ab89bcec5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:50.150859+00:00
-- url     : https://prove2.me/submissions/cab2c9e1-5224-42c2-9dda-107f6b5be55b

import Mathlib
import Definitions.hex_8c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHens
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_1d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHensStatement
import Theorems.hex_86.hex_bf.Thm_GlobalTheory_Henselisation_flat_hens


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R], Module.Flat R (Hens R) := by
  first | exact @GlobalTheory.Henselisation.flat_hens | exact GlobalTheory.Henselisation.flat_hens | (intros; apply GlobalTheory.Henselisation.flat_hens <;> assumption)
end _root_.GlobalTheory.T
