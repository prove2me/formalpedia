-- Prove2me | solution 1 for CrystallineSemistableComparison.D.out_of_rin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:57:10.576847+00:00
-- url     : https://prove2.me/submissions/0fe0c9a4-1dba-4d71-b926-a2f069e1fb54

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_30.hex_d0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesUnOne
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Definitions.hex_5d.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_UDAuxFil
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Theorems.hex_42.hex_86.Thm_CrystallineSemistableComparison_D_un_kill
import Theorems.hex_f7.hex_b9.Thm_CrystallineSemistableComparison_D_acr_kill
import Theorems.hex_b8.hex_d4.Thm_CrystallineSemistableComparison_D_fil_kill
import Theorems.hex_7b.hex_ac.Thm_CrystallineSemistableComparison_D_des_of_map
import Theorems.hex_f9.hex_c9.Thm_CrystallineSemistableComparison_D_des_Acr
import Theorems.hex_f4.hex_94.Thm_CrystallineSemistableComparison_D_des_Fil
import Theorems.hex_94.hex_58.Thm_CrystallineSemistableComparison_D_des_Un
import Theorems.hex_5d.hex_4a.Thm_CrystallineSemistableComparison_D_wm_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (h : RIn l) : Out l := fun s hs n => by
  have hw := wm_span l h.1 s hs n
  refine ⟨?_, ?_, fun r => ?_⟩
  · exact des_of_map l (UnF l n) (RingHom.id _) n (fun A x => un_kill l A n x) (des_Un l h.1 h.2.2.2.1 n) s hw
  · exact des_of_map l (AcrF l n) (algebraMap _ _) n (fun A x => acr_kill l A n x) (des_Acr l h.1 h.2.1 h.2.2.1 n) s hw
  · exact des_of_map l (FilF l n r) (algebraMap _ _) n (fun A x => fil_kill l A n r x) (des_Fil l h n r) s hw
end CrystallineSemistableComparison.D
