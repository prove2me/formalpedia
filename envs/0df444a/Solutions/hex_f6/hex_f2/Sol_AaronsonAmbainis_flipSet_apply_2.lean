-- Prove2me | solution 2 for AaronsonAmbainis.flipSet_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:39:53.311177+00:00
-- url     : https://prove2.me/submissions/ed84376b-e8f5-4460-9b24-b4d18152dcb1

import Definitions.hex_d6.hex_7c.Def_AaronsonAmbainis_AllPairsDefs
import Definitions.hex_e7.hex_86.Def_AaronsonAmbainis_TwoSided_Basic
set_option autoImplicit true
open AaronsonAmbainis
open Finset
variable {ι : Type*} [DecidableEq ι]
theorem solution (x : Cube ι) (S : Finset ι) (i : ι) :
    flipSet x S i = if i ∈ S then !(x i) else x i := by 
  rfl
