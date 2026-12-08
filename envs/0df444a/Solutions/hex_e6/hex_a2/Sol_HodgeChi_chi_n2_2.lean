-- Prove2me | solution 2 for HodgeChi.chi_n2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:33:46.961379+00:00
-- url     : https://prove2.me/submissions/cd9ed27d-b384-4673-84eb-1099fc0e75dd

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution (d : ℚ) :
    d ^ 3 - 4 * d ^ 2 + 6 * d = 6 * d - 4 * d ^ 2 + d ^ 3 := by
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
