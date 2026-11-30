-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevR.root_of_unity_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:36:46.144771+00:00
-- url     : https://prove2.me/submissions/f5fb786f-3f9c-48f6-818d-713aad6cfda1

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
namespace Formalism.MainNotions.UnusedSlot80.LevR
theorem _root_.solution (l : ℕ) [Fact l.Prime] : IsPrimitiveRoot ((D.loc l).ζQ 1) l := by
  have h1 : (D.loc l).ζQ 1 ^ l = 1 := by
    rw [(D.loc l).ζQ_succ 0, (D.loc l).ζQ_zero]
  have ho := orderOf_eq_prime h1 (D.loc l).ζQ_one
  have := IsPrimitiveRoot.orderOf ((D.loc l).ζQ 1)
  rwa [ho] at this
end Formalism.MainNotions.UnusedSlot80.LevR
