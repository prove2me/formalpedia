-- Prove2me | solution 1 for YM210.mul_comm_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:36:23.43824+00:00
-- url     : https://prove2.me/submissions/d95f3cfb-d3ae-4cad-a600-b16955341c4f

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ
import Theorems.hex_28.hex_81.Thm_YM210_add_mul_p
import Theorems.hex_2a.hex_93.Thm_YM210_one_mul_p
import Theorems.hex_4e.hex_f9.Thm_YM210_zero_mul_p

open YM210

theorem solution (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (zero_mul_p a).symm
  | b + 1 =>
    Eq.trans (congrArg (· + a) (solution a b))
      (Eq.trans (congrArg (b * a + ·) (one_mul_p a).symm)
        (add_mul_p b 1 a).symm)
