-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_Fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:40:01.166572+00:00
-- url     : https://prove2.me/submissions/92e6501a-9dbd-4fd6-91a5-3591c8054fe5

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_30.hex_d0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesUnOne
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Definitions.hex_5d.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_UDAuxFil
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Theorems.hex_f9.hex_c9.Thm_CrystallineSemistableComparison_D_des_Acr
import Theorems.hex_8b.hex_10.Thm_CrystallineSemistableComparison_D_des_Fil_of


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
theorem _root_.solution (h : RIn l) (n r k : ℕ) : Des (FilF l n r) (algebraMap (Ainf l) (Acris l) (rtW l k)) :=
  des_Fil_of l h (fun n k => des_Acr l h.1 h.2.1 h.2.2.1 n k) n r k
end CrystallineSemistableComparison.D
