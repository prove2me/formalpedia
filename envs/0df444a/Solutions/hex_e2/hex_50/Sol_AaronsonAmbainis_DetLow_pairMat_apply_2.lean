-- Prove2me | solution 2 for AaronsonAmbainis.DetLow.pairMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:41:57.281729+00:00
-- url     : https://prove2.me/submissions/62ddfd30-a128-42db-a0a1-4f9ecdb8907c

import Definitions.hex_fa.hex_35.Def_AaronsonAmbainis_DetLow_Basic
import Definitions.hex_21.hex_d1.Def_AaronsonAmbainis_DetLow_RowOps
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.DetLow
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (g : Cube ι → Bool) (j : ι) (x y : Ones g) :
    pairMat g j x y = if x.1 j = true ∧ y.1 = flipSet x.1 {j} then 1 else 0 := by 
  rfl
