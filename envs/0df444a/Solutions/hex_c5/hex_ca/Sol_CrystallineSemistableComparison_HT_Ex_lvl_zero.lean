-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Ex.lvl_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:54:35.212826+00:00
-- url     : https://prove2.me/submissions/ff2c9a90-f85b-41a8-9b60-b532ddae2474

import Mathlib
import Definitions.hex_a9.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CmpPutrNe
import Definitions.hex_8c.hex_07.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ReductionCommutesTMor
import Definitions.hex_0b.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EpsTA
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Definitions.hex_3e.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_AtlasOf
import Definitions.hex_e5.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ExistsIsLiftOfEtP
import Theorems.hex_c8.hex_3a.Thm_CrystallineSemistableComparison_HT_Ex_sub_triv
import Theorems.hex_c3.hex_d6.Thm_CrystallineSemistableComparison_HT_Ex_pd_triv
import Theorems.hex_c5.hex_a2.Thm_CrystallineSemistableComparison_B_acr_zero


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
theorem _root_.solution (N j : ℕ) : Lvl F κ ht N j 0 :=
  ⟨fun r _ _ => (pd_triv (Lc F κ false 0) ((base l).cris 0) (acr_zero (base l)) (r + N) j).elim _ _,
    fun _ => ⟨0, (sub_triv (TT (F.pt κ) N 0) (fun T => acr_zero T.1.obj) j).elim _ _⟩⟩
end CrystallineSemistableComparison.HT.Ex
