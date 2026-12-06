-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.eM_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:12.234575+00:00
-- url     : https://prove2.me/submissions/ff8c8c1f-05af-40ce-a21c-63924350184f

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_0a.hex_d5.Thm_CrystallineSemistableComparison_HT_eM_rt
import Theorems.hex_73.hex_c6.Thm_CrystallineSemistableComparison_HT_one_cup
import Theorems.hex_62.hex_e9.Thm_CrystallineSemistableComparison_E_Main_fCup
import Theorems.hex_5f.hex_ae.Thm_CrystallineSemistableComparison_E_Main_lcNat
import Theorems.hex_8d.hex_c2.Thm_CrystallineSemistableComparison_E_cupOne
import Theorems.hex_22.hex_d8.Thm_CrystallineSemistableComparison_E_etIn
import Theorems.hex_d4.hex_c3.Thm_GlobalTheory_CompanionTheory_EtCupF_fCup
import Theorems.hex_7c.hex_27.Thm_GlobalTheory_CompanionTheory_LcNatProof_lcNat
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH GlobalTheory.EtC E E.Main
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (H : RIn l) (r : Roots l) (M : Model l K) (n : ℕ) :
    eM lcNat H r M n 0 0 (one (l ^ n) (sch.obj (gb M))) = CH.oneH (AcrEl M.P n) := by
  have h := fCup etIn lcNat l H r K M n 0 0 0 (add_zero 0) 0 0 0 rfl (one (l ^ n) (sch.obj (gb M))) (rootClass 0 (r.zetaX M n))
  have h1 := congrArg (eM lcNat H r M n 0 0) (one_cup r M n (rootClass 0 (r.zetaX M n)))
  have h2 := congrArg ((mulP (AcrEl M.P n)).cup (add_zero 0) (eM lcNat H r M n 0 0 (one (l ^ n) (sch.obj (gb M))))) (eM_rt H r M n 0)
  have h3 : (mulP (AcrEl M.P n)).cup (add_zero 0) (eM lcNat H r M n 0 0 (one (l ^ n) (sch.obj (gb M)))) (CH.oneH (AcrEl M.P n)) =
      eM lcNat H r M n 0 0 (one (l ^ n) (sch.obj (gb M))) := cupOne _ _ _ _ _
  exact h3.symm.trans (h2.symm.trans (h.symm.trans (h1.trans (eM_rt H r M n 0))))
end CrystallineSemistableComparison.HT
