-- Prove2me | solution 1 for LateralTheory.E.PartDirectedPf.PartDirected_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:06:26.891519+00:00
-- url     : https://prove2.me/submissions/20bb0e47-3005-44f3-84ee-f055f6d09aa5

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_90.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_PartDirectedPf
import Theorems.hex_fb.hex_57.Thm_LateralTheory_E_PartDirectedPf_le_meet_left
import Theorems.hex_1e.hex_01.Thm_LateralTheory_E_PartDirectedPf_le_meet_right
import Theorems.hex_1a.hex_ba.Thm_LateralTheory_E_PartDirectedPf_part_nonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.PartDirectedPf
local notation "PT" => LateralTheory.E.PartDiagCut.Part
variable {A : Type} [CommRing A]
namespace LateralTheory.E.PartDirectedPf
theorem _root_.solution : LateralTheory.E.PartDiagCut.PartDirected := by
  intro A _
  exact ⟨⟨fun P Q => ⟨meet P Q, le_meet_left P Q, le_meet_right P Q⟩⟩, part_nonempty A⟩
end LateralTheory.E.PartDirectedPf
