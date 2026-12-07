-- Prove2me | solution 2 for CrystallineSemistableComparison.Onto.CosieveSiteLaws.inU_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:08:46.73763+00:00
-- url     : https://prove2.me/submissions/5ff6e13d-ee67-472b-afc3-b0854346c8d3

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.CosieveSiteLaws
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}}
theorem solution (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens) (T : Thick (smFun Z q)) :
    inU q V T ↔ ⊤ ≤ ptZ q T ⁻¹ᵁ V := by 
  exact Iff.rfl
