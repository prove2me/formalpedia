-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.tools_unramified_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:56:43.844125+00:00
-- url     : https://prove2.me/submissions/9e9c718f-37db-490d-93e0-f51f62b9ce13

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_UnusedSlot80_levCoeff_of
import Theorems.hex_79.hex_42.Thm_Formalism_MainNotions_UnusedSlot80_tools_unramified_of_level_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) : FiltrationPropertiesTheorem D HW F Cm := fun h =>
  tools_unramified_of_level_coeff D HW F Cm (levCoeff_of D HW F Cm h) h
end Formalism.MainNotions.UnusedSlot80
