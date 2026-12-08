-- Prove2me | solution 3 for AaronsonAmbainis.DetBij.agMon_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:14.677959+00:00
-- url     : https://prove2.me/submissions/ff99d236-f7e8-4647-bc13-5eba64312b7f

import Definitions.hex_62.hex_27.Def_AaronsonAmbainis_DetBij_Basic
import Definitions.hex_dd.hex_3c.Def_AaronsonAmbainis_DetBij_Identity
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.DetBij
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
theorem solution (x z : Cube ι) : agMon x z = ∏ i, fAg x z i := by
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
  | (try unfold agMon; try unfold fAg; first | rfl | ring | abel | norm_num | simp_all | grind)
