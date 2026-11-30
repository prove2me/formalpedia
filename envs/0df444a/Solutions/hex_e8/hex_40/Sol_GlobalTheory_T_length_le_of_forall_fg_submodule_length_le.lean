-- Prove2me | solution 1 for GlobalTheory.T.length_le_of_forall_fg_submodule_length_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:26:13.66013+00:00
-- url     : https://prove2.me/submissions/a37c483c-ffdc-4275-97c4-18fe6deabcad

import Mathlib
import Definitions.hex_a8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthLeOfForallFgSubmoduleLengthLe
import Mathlib
import Definitions.hex_cd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthLeOfForallFgSubmoduleLengthLeStatement
import Theorems.hex_56.hex_82.Thm_GlobalTheory_length_le_of_forall_fg_length_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (b : ℕ∞), (∀ N : Submodule O M, N.FG → Module.length O N ≤ b) → Module.length O M ≤ b := by
  first | exact @GlobalTheory.length_le_of_forall_fg_length_le | exact GlobalTheory.length_le_of_forall_fg_length_le | (intros; apply GlobalTheory.length_le_of_forall_fg_length_le <;> assumption)
end _root_.GlobalTheory.T
