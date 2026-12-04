-- Prove2me | solution 1 for CompanionTheory.KM.Cris.pullD_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:00:03.514285+00:00
-- url     : https://prove2.me/submissions/46128eff-c435-4f5c-b8a3-44ddae9f7b15

import Definitions.hex_3a.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_QFrobEqSchMap
import Definitions.hex_2d.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_PullDSchMapId
import Theorems.hex_3b.hex_be.Thm_CompanionTheory_KM_Cris_limS_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison GlobalTheory.LogCris DividedPowers
open CompanionTheory CompanionTheory.KM CompanionTheory.KM.Cris
variable (l : ℕ) [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O] (ρ : O →+* k)
namespace CompanionTheory.KM.Cris
theorem _root_.solution (F : B.Fn O) (j : ℕ) (x : Wc.D l F ρ j) : Wc.pullD l ρ (mapId F) j x = x := by
  unfold Wc.pullD
  rw [limS_id, LinearMap.baseChange_id]
  rfl
end CompanionTheory.KM.Cris
