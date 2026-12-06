-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.Ex.lvl_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:02:07.098773+00:00
-- url     : https://prove2.me/submissions/32b614f7-3b77-4e27-bf4c-71df8e05b260

import Mathlib
import Definitions.hex_a9.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CmpPutrNe
import Definitions.hex_8c.hex_07.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ReductionCommutesTMor
import Definitions.hex_0b.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EpsTA
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Definitions.hex_3e.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_AtlasOf
import Definitions.hex_e5.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ExistsIsLiftOfEtP
import Theorems.hex_c5.hex_ca.Thm_CrystallineSemistableComparison_HT_Ex_lvl_zero
import Theorems.hex_f5.hex_5b.Thm_CrystallineSemistableComparison_HT_Ex_lvl_pos
import Theorems.hex_d3.hex_92.Thm_CrystallineSemistableComparison_B_global_of
import Theorems.hex_fc.hex_06.Thm_CrystallineSemistableComparison_B_local_of
import Theorems.hex_d0.hex_72.Thm_CrystallineSemistableComparison_B_slow_id
import Theorems.hex_5e.hex_b1.Thm_CrystallineSemistableComparison_D_out
import Theorems.hex_a3.hex_b7.Thm_CrystallineSemistableComparison_HT_eps_tA
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id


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
theorem _root_.solution {d : ℕ} (𝒜 : F.Atlas d) (j : ℕ) : ∃ N, ∀ n, Lvl F κ ht N j n :=
  (global_of (local_of (D.out l)) d j).imp fun N hN n => (eps_tA l).elim fun ε h => h.elim fun u hu =>
    match n with
    | 0 => lvl_zero F κ ht N j
    | n + 1 => lvl_pos F κ ht ε u hu N j (n + 1) (hN F κ ε false (n + 1) id slow_id n.succ_ne_zero (Or.inl rfl) 𝒜)
end CrystallineSemistableComparison.HT.Ex
