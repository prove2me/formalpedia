-- Prove2me | solution 3 for SmallRatio.den_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:10.620479+00:00
-- url     : https://prove2.me/submissions/8060bf9b-df8b-4e7f-972d-68d2be596cbe

module
public import Definitions.hex_7b.hex_65.Def_SmallRatio_Defs
public import Definitions.hex_ce.hex_e4.Def_SmallRatio_Euclid
set_option autoImplicit true
@[expose] public section
public section
open SmallRatio
open Finset
variable {k h : ℕ}
theorem solution (j : ℕ) :
    den k h (j + 2) = rem k h j / rem k h (j + 1) * den k h (j + 1) + den k h j := by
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
  | (try unfold den; try unfold rem; first | rfl | omega | ring | norm_num | simp_all | grind)
