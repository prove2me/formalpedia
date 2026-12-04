-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.resM_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:38:09.129475+00:00
-- url     : https://prove2.me/submissions/e9097672-6a00-4140-8c62-daaed3f4e205

import Mathlib
import Definitions.hex_00.hex_a7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsDlogFirstChernClass
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_8b.hex_bc.Thm_CrystallineSemistableComparison_P_adj_mor
import Theorems.hex_f3.hex_f6.Thm_CrystallineSemistableComparison_Pb_refl
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (h : ∀ T, Q T) (r r' : ℤ) (n : ℕ) : Function.Bijective ((resM Q r r').pull n) := by
  have e1 : Q.ι.EssSurj := ⟨fun T => ⟨⟨T, h T⟩, ⟨Iso.refl _⟩⟩⟩
  have e2 : Q.ι.IsEquivalence := {}
  have : (resM Q r r').G.IsLeftAdjoint := inferInstanceAs Q.ι.IsLeftAdjoint
  exact CrystallineSemistableComparison.P.adj_mor _ (fun _ => Function.bijective_id) n
end CrystallineSemistableComparison.HT
