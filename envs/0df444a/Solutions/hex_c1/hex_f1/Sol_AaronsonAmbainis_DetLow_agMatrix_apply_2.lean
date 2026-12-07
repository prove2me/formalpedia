-- Prove2me | solution 2 for AaronsonAmbainis.DetLow.agMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:45.950922+00:00
-- url     : https://prove2.me/submissions/b18b1fcc-f1aa-431e-8290-08a2db5f4608

import Definitions.hex_fa.hex_35.Def_AaronsonAmbainis_DetLow_Basic
import Definitions.hex_21.hex_d1.Def_AaronsonAmbainis_DetLow_RowOps
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.DetLow
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
theorem solution (g : Cube ι → Bool) (x z : Ones g) :
    agMatrix g x z = agMon x.1 z.1 := by 
  rfl
