-- Prove2me | solution 2 for PascalMinusOne.parityDigitSums_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:09.371207+00:00
-- url     : https://prove2.me/submissions/1b3eeed4-377b-422d-80cd-e1e3eb244052

import Mathlib.Data.Nat.Digits.Lemmas
import Definitions.hex_93.hex_40.Def_PascalMinusOne_Digits
set_option autoImplicit true
open PascalMinusOne
theorem solution : parityDigitSums [] = (0, 0) := by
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
  | (try unfold parityDigitSums; first | rfl | simp_all | ring | omega | grind | aesop)
