-- Prove2me | solution 3 for AaronsonAmbainis.flipSet_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:15.42966+00:00
-- url     : https://prove2.me/submissions/01554a8c-ba67-4b5a-af96-8821182ad0c3

import Definitions.hex_d6.hex_7c.Def_AaronsonAmbainis_AllPairsDefs
import Definitions.hex_e7.hex_86.Def_AaronsonAmbainis_TwoSided_Basic
set_option autoImplicit true
open AaronsonAmbainis
open Finset
variable {ι : Type*} [DecidableEq ι]
theorem solution (x : Cube ι) (S : Finset ι) (i : ι) :
    flipSet x S i = if i ∈ S then !(x i) else x i := by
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
  | (try unfold flipSet; first | rfl | simp_all | ring | omega | grind | aesop)
