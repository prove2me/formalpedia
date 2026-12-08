-- Prove2me | solution 3 for AaronsonAmbainis.DetLow.agMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:05.782548+00:00
-- url     : https://prove2.me/submissions/41793323-73e3-424f-9eae-cb3ae06d4b15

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
  | (try unfold agMatrix; try unfold agMon; first | rfl | simp_all | ring | omega | grind | aesop)
