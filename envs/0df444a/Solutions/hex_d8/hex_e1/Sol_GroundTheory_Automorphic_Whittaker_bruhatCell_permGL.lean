-- Prove2me | solution 1 for GroundTheory.Automorphic.Whittaker.bruhatCell_permGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T04:45:16.8528+00:00
-- url     : https://prove2.me/submissions/7459bef0-63af-4ca1-bb2b-520bbd5bf148

import Mathlib
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_18.hex_58.Def_GroundTheory_AutomorphicForms_WhittakerCells
import Theorems.hex_4a.hex_d8.Thm_GroundTheory_Automorphic_Whittaker_bruhatCell_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Matrix DoubleCoset
variable {F : Type*} [Field F] {n : ℕ}
namespace GroundTheory.Automorphic.Whittaker
theorem _root_.solution (w : Equiv.Perm (Fin n)) : bruhatCell (permGL F w) = w :=
  bruhatCell_eq_iff.2 (mem_doubleCoset_self _ _ _)
end GroundTheory.Automorphic.Whittaker
