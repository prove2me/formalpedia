-- Prove2me | solution 1 for GlobalTheory.T.HeckeAlgebraTheorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:38:55.576218+00:00
-- url     : https://prove2.me/submissions/86712798-4b70-44f6-8dfe-5183b6a5474c

import Mathlib
import Definitions.hex_1f.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeAlgebraStatement
import Definitions.hex_3c.hex_f3.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_InhabitedFinite
import Definitions.hex_43.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeAlgebraStatementStatement
import Theorems.hex_09.hex_a5.Thm_GlobalTheory_CompanionTheory_HeckeBern_stHecke


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : StHecke := by
  first | exact @GlobalTheory.CompanionTheory.HeckeBern.stHecke | exact GlobalTheory.CompanionTheory.HeckeBern.stHecke | (intros; apply GlobalTheory.CompanionTheory.HeckeBern.stHecke <;> assumption)
end _root_.GlobalTheory.T
