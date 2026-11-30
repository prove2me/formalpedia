-- Prove2me | solution 1 for CrystallineSemistableComparison.P.cech_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:11:39.413954+00:00
-- url     : https://prove2.me/submissions/524ace65-f697-4924-81b0-6a94ddad12b7

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
import Theorems.hex_c7.hex_e5.Thm_CrystallineSemistableComparison_P_cech_row
import Theorems.hex_4d.hex_45.Thm_CrystallineSemistableComparison_P_dc_row
import Theorems.hex_35.hex_09.Thm_CrystallineSemistableComparison_P_upTo_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {E' E : C ⥤ Type t} (p : E' ⟶ E) (F : C ⥤ ModuleCat.{w} R), (∀ T, Function.Surjective (p.app T)) → ∀ n, Function.Bijective ((cechAugRow p F).edge.mapH n) := by
  intro R _ C _ E' E p F hp n
  have := CrystallineSemistableComparison.P.dc_row (cechAugRow p F) 1 (CrystallineSemistableComparison.P.cech_row p F hp) n
  rw [one_pow] at this
  exact (CrystallineSemistableComparison.P.upTo_alg _ (LinearMap.id (R := R)) 1 1).2.2.2.2.1 this
end CrystallineSemistableComparison.P
