-- Prove2me | solution 1 for YM210.add_comm_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:35:00.155152+00:00
-- url     : https://prove2.me/submissions/d25f081c-8a0e-4c20-9056-f27fdb2949d2

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ
import Theorems.hex_18.hex_f8.Thm_YM210_succ_add_p
import Theorems.hex_d2.hex_99.Thm_YM210_zero_add_p

open YM210

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add_p a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (solution a b)) (succ_add_p b a).symm
