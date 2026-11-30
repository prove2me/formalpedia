-- Prove2me | solution 1 for LateralTheory.E.LeafGeomPfLoc.unit_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:08.4722+00:00
-- url     : https://prove2.me/submissions/5472c2f9-18d7-44ed-8381-48eca93710fb

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafGeomPfLoc
namespace LateralTheory.E.LeafGeomPfLoc
theorem _root_.solution {X : Scheme.{0}} (f : Γ(X, ⊤)) {V : X.Opens} (h : V ≤ X.basicOpen f) :
    IsUnit ((X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom f) := by
  have hu := X.toRingedSpace.isUnit_res_basicOpen (U := ⊤) f
  have := hu.map (X.presheaf.map (homOfLE h).op).hom
  erw [← CommRingCat.comp_apply, ← Functor.map_comp] at this
  exact this
end LateralTheory.E.LeafGeomPfLoc
