-- Prove2me | solution 2 for TreeStack.OrientedBranch.childBranch_parent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:39.886327+00:00
-- url     : https://prove2.me/submissions/2a3a0955-d634-4fb7-96ec-19a22b88b42b

import Mathlib
import Definitions.hex_5c.hex_a5.Def_TreeStack_Basic
import Definitions.hex_f0.hex_30.Def_TreeStack_Branch
set_option autoImplicit false
open TreeStack
open TreeStack.OrientedBranch
variable {V : Type*} [Fintype V] {T : FiniteTree V}
theorem solution (B : OrientedBranch T) (c : B.Child) :
    (B.childBranch c).parent = B.root := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold B.childBranch; try unfold parent; try unfold B.root; first | rfl | ring | abel | norm_num | simp_all | grind)
