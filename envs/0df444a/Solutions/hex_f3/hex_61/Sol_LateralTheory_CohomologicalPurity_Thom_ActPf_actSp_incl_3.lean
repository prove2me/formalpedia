-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.Thom.ActPf.actSp_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:36:33.93948+00:00
-- url     : https://prove2.me/submissions/c6dad03f-46f2-4741-8792-a0039f199c79

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_a5.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.ActPf
variable {d : ℕ} {A : Type} [CommRing A]
theorem solution (M : Matrix (Fin d) (Fin d) A) (hM : IsUnit M.det) {E : Spc}
    (a : E ⟶ Pj (d + 1) 1) (b : E ⟶ sp A) :
    actSp M hM le_rfl a b ≫ Pj.incl (d + 1) = actSp M hM (Nat.zero_le 1) (a ≫ Pj.incl (d + 1)) b := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold actSp; try unfold le_rfl; try unfold Pj.incl; first | rfl | omega | ring | norm_num | simp_all | grind)
