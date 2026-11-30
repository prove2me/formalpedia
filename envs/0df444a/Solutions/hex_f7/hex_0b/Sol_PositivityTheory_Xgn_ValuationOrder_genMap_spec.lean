-- Prove2me | solution 1 for PositivityTheory.Xgn.ValuationOrder.genMap_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:02:38.398258+00:00
-- url     : https://prove2.me/submissions/d650ee37-3f93-4a47-b36d-0e069703c385

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_46.hex_28.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ValuationOrder
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace PositivityTheory.Xgn.ValuationOrder
theorem _root_.solution {p q : X} (hp : genPt ξ ⤳ p) (hpq : p ⤳ q) (s : X.presheaf.stalk q) :
    genMap ξ ⟨p, hp⟩ ((X.presheaf.stalkSpecializes hpq).hom s) = genMap ξ ⟨q, hp.trans hpq⟩ s := by
  have h1 : X.presheaf.stalkSpecializes hpq ≫ X.presheaf.stalkSpecializes hp ≫ Scheme.stalkClosedPointTo ξ =
      X.presheaf.stalkSpecializes (hp.trans hpq) ≫ Scheme.stalkClosedPointTo ξ := by
    rw [← X.presheaf.stalkSpecializes_comp hp hpq]
    exact (Category.assoc _ _ _).symm
  have h2 := congrArg (fun f => CommRingCat.Hom.hom f s) h1
  rw [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2
end PositivityTheory.Xgn.ValuationOrder
