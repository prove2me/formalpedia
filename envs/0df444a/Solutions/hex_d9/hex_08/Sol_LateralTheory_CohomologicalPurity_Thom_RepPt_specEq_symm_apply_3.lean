-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.Thom.RepPt.specEq_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:21.729193+00:00
-- url     : https://prove2.me/submissions/340b0e64-38ae-4bfd-92ba-f24a68375fa2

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold specEq; try unfold symm; try unfold Scheme; first | rfl | simp_all | ring | omega | grind | aesop)
