-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.AffineRelativeForms.res_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:12:19.686092+00:00
-- url     : https://prove2.me/submissions/c6e1352d-3e4b-4f7e-8934-c2cf0ab84051

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf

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
universe w w' w''
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.AffineRelativeForms
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R)
  (U Q : ObjectProperty C)
namespace CrystallineSemistableComparison.Onto.AffineRelativeForms
theorem _root_.solution (hQ : Cosieve Q) (hle : U ⊓ Q ≤ U) (n : ℕ) : Function.Surjective ((resU F hle).pullC n) := by
  classical
  intro z
  refine ⟨fun s => if hs : Q (s.obj 0).obj then z (liftQ U Q hQ s hs) else 0, ?_⟩
  funext s
  have hs : Q ((s ⋙ ObjectProperty.ιOfLE hle).obj 0).obj := (s.obj 0).property.2
  change (if hs : Q ((s ⋙ ObjectProperty.ιOfLE hle).obj 0).obj then z (liftQ U Q hQ _ hs) else 0) = z s
  rw [dif_pos hs]
  rfl
end CrystallineSemistableComparison.Onto.AffineRelativeForms
