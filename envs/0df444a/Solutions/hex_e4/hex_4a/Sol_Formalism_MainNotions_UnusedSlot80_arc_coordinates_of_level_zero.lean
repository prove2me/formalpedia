-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.arc_coordinates_of_level_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:11:12.380737+00:00
-- url     : https://prove2.me/submissions/37032e2a-c8b9-4133-b211-33806685b445

import Definitions.hex_7d.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecCritAll
import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Theorems.hex_25.hex_51.Thm_Formalism_MainNotions_UnusedSlot80_membership_criterion_of_level_zero
import Theorems.hex_45.hex_ca.Thm_Formalism_MainNotions_UnusedSlot80_arc_coordinates_of_membership


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h0 : SecCrit0L D HW) : ArcCoordinatesTheorem D HW F Cm := fun h =>
  arc_coordinates_of_membership D HW F Cm (membership_criterion_of_level_zero D HW F Cm h h0) h
end Formalism.MainNotions.UnusedSlot80
