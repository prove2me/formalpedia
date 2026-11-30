-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot35.extension_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:46:18.994004+00:00
-- url     : https://prove2.me/submissions/90e985cf-7146-47c9-ba92-51d05864d55e

import Mathlib
import Definitions.hex_ca.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionClauses
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_8e.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionInvariantClause
import Theorems.hex_05.hex_02.Thm_Formalism_MainNotions_UnusedSlot35_ExtCPf_coreExt_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot35
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot35
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) :
    Formalism.MainNotions.UnusedSlot35.ExtensionClassTheorem D HW F := by
  intro hadm
  obtain ⟨-, h8, hU⟩ := hadm
  intro l _ K s LL h
  exact ExtCPf.coreExt_of _ ((F l).E K s LL h).tie (h8 l K s LL h) (hU l K s LL h).1
end Formalism.MainNotions.UnusedSlot35
