-- Prove2me | solution 3 for SphereOddDegree.classifyingHomAb_comp_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:40.128603+00:00
-- url     : https://prove2.me/submissions/d152d10a-acd0-4e1d-8386-0d167d9c9a3d

import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory
theorem solution (n : ℕ) (x : RP n) :
    (classifyingHomAb n x).comp Abelianization.of = classifyingHom n x := by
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
  | (try unfold classifyingHomAb; try unfold comp; try unfold Abelianization.of; first | rfl | omega | ring | norm_num | simp_all | grind)
