-- Prove2me | solution 3 for AaronsonAmbainis.flipSet_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:44:47.400767+00:00
-- url     : https://prove2.me/submissions/149ac756-7281-432c-a543-250aa5c7b7a3

import Definitions.hex_d6.hex_7c.Def_AaronsonAmbainis_AllPairsDefs
import Definitions.hex_e7.hex_86.Def_AaronsonAmbainis_TwoSided_Basic
set_option autoImplicit true
open AaronsonAmbainis
open Finset
variable {ι : Type*} [DecidableEq ι]
theorem solution (x : Cube ι) : flipSet x ∅ = x := by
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
