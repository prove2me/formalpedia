-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Thom.RepPt.specEq_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:41:48.329585+00:00
-- url     : https://prove2.me/submissions/1081be84-5cb4-426b-adfc-3c8a99193a1b

import Definitions.hex_db.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRep0OfVec
import Definitions.hex_88.hex_76.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRepPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.RepPt
theorem solution (U : Scheme.{0}) (B : Type) [CommRing B] (f : U ⟶ Spec (CommRingCat.of B)) :
    (specEq U B).symm f = (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ f.appTop := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
