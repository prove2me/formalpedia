-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Ex.lvl_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:49:51.24559+00:00
-- url     : https://prove2.me/submissions/ac83a607-432e-434c-b4b4-a103cf2a4cea

import Mathlib
import Definitions.hex_a9.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CmpPutrNe
import Definitions.hex_8c.hex_07.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ReductionCommutesTMor
import Definitions.hex_0b.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EpsTA
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Definitions.hex_3e.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_AtlasOf
import Definitions.hex_e5.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ExistsIsLiftOfEtP
import Theorems.hex_1b.hex_a8.Thm_CrystallineSemistableComparison_HT_Ex_back
import Theorems.hex_b6.hex_87.Thm_CrystallineSemistableComparison_B_pdFlt_zero
import Theorems.hex_d0.hex_72.Thm_CrystallineSemistableComparison_B_slow_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_61.hex_93.Thm_P2M_CrystallineSemistableComparison_HT_Rees_inj__b43fd1c12c2d
import Theorems.hex_fa.hex_f6.Thm_P2M_CrystallineSemistableComparison_HT_Rees_surj__6ea632a280ef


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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg B
variable {l : ℕ} [Fact l.Prime]
open CrystallineSemistableComparison.HT.Ex
variable {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (ht : TFil l)
namespace CrystallineSemistableComparison.HT.Ex
theorem _root_.solution (ε : Eps l) (u : Acris l) (hu : tA l = ε.μ * u) (N j n : ℕ)
    (h : RI ((Polynomial.X : Polynomial ℤ) ^ N) j (flt F κ ε false n id slow_id).rees (gT F κ false n)) : Lvl F κ ht N j n :=
  ⟨fun r x hx => Rees.inj' (flt F κ ε false n id slow_id) (βMor F κ false n) (fun _ => Function.bijective_id)
      (fun r => TT (F.pt κ) r n) (back F κ n) h le_rfl hu r _ _ x hx,
    fun y => Rees.surj' (flt F κ ε false n id slow_id) (βMor F κ false n) (fun _ => Function.bijective_id)
      (fun r => TT (F.pt κ) r n) (pdFlt_zero _ _ id slow_id _ _) h le_rfl hu _ _ y⟩
end CrystallineSemistableComparison.HT.Ex
