-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_Fil_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:48:40.889298+00:00
-- url     : https://prove2.me/submissions/da676635-c638-4a45-bad8-09f693dcaf9a

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_30.hex_d0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesUnOne
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
import Definitions.hex_5d.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_UDAuxFil
import Theorems.hex_94.hex_58.Thm_CrystallineSemistableComparison_D_des_Un
import Theorems.hex_88.hex_f8.Thm_CrystallineSemistableComparison_D_des_ses
import Theorems.hex_40.hex_2a.Thm_CrystallineSemistableComparison_D_des_span
import Theorems.hex_9c.hex_75.Thm_CrystallineSemistableComparison_D_grF_exact
import Theorems.hex_17.hex_1a.Thm_CrystallineSemistableComparison_D_grF_nat
import Theorems.hex_20.hex_d4.Thm_CrystallineSemistableComparison_D_grF_smul
import Theorems.hex_df.hex_55.Thm_CrystallineSemistableComparison_D_grF_surj
import Theorems.hex_40.hex_89.Thm_CrystallineSemistableComparison_D_incF_inj
import Theorems.hex_64.hex_64.Thm_CrystallineSemistableComparison_D_incF_nat
import Theorems.hex_cd.hex_9b.Thm_CrystallineSemistableComparison_D_incF_smul
import Theorems.hex_84.hex_b5.Thm_CrystallineSemistableComparison_D_rtW_dvd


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
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (h : RIn l) (n r k : ℕ) (ih : Des (FilF l n r) (algebraMap (Ainf l) (Acris l) (rtW l (k + 2)))) :
    Des (FilF l n (r + 1)) (algebraMap (Ainf l) (Acris l) (rtW l k)) := by
  have hs := (des_ses (algebraMap (Ainf l) (Acris l)) (algebraMap (Ainf l) (Acris l)) (RingHom.id (Ainf l)) (testι l)
    (FilF l n (r + 1)) (FilF l n r) (UnF l n) (fun A => incF A n r) (fun A => grF h.2.2.2.2 A n r)
    (fun A a x => incF_smul A n r a x) (fun A a x => grF_smul h.2.2.2.2 A n r a x)
    (fun f x => incF_nat f n r x) (fun f x => grF_nat h.2.2.2.2 f n r x)
    (fun A => incF_inj A n r) (fun A => grF_exact h.2.2.2.2 A n r) (fun A => grF_surj h.2.2.2.2 A n r) (rtW l (k + 2))).2 ih
    (des_Un l h.1 h.2.2.2.1 n (k + 2))
  exact des_span (testι l) (FilF l n (r + 1)) {algebraMap (Ainf l) (Acris l) (rtW l (k + 2) ^ 3)} (by
    rintro a rfl; exact Or.inl hs) _ (Ideal.mem_span_singleton.2 (map_dvd _ (rtW_dvd l k).1))
end CrystallineSemistableComparison.D
