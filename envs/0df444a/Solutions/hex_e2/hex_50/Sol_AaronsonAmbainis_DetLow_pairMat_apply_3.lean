-- Prove2me | solution 3 for AaronsonAmbainis.DetLow.pairMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:35.903247+00:00
-- url     : https://prove2.me/submissions/a4fdfbb7-0ab3-4125-a9fa-fa5aa013a3ec

import Definitions.hex_fa.hex_35.Def_AaronsonAmbainis_DetLow_Basic
import Definitions.hex_21.hex_d1.Def_AaronsonAmbainis_DetLow_RowOps
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.DetLow
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (g : Cube ι → Bool) (j : ι) (x y : Ones g) :
    pairMat g j x y = if x.1 j = true ∧ y.1 = flipSet x.1 {j} then 1 else 0 := by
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
  | (try unfold pairMat; try unfold true; try unfold flipSet; first | rfl | simp_all | ring | omega | grind | aesop)
