-- Prove2me | solution 2 for GlobalTheory.T.wachLattice_usedProperties_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:13.358345+00:00
-- url     : https://prove2.me/submissions/2a6bb873-e850-44f2-9911-f1130e9cc7fb

import Mathlib
import Definitions.hex_49.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeUsedPropertiesOfAdmitted
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_06.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeUsedPropertiesOfAdmittedStatement
import Theorems.hex_0e.hex_f3.Thm_GlobalTheory_WachQN_qN_of_admitted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), tableLineDegreeTwo.admitted D HW F Cm → ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL), GlobalTheory.WachUse.QN ((HW l).W K 1 LL hA.2.2) := by
  first | exact @GlobalTheory.WachQN.qN_of_admitted | exact GlobalTheory.WachQN.qN_of_admitted | (intros; apply GlobalTheory.WachQN.qN_of_admitted <;> assumption)
end _root_.GlobalTheory.T
