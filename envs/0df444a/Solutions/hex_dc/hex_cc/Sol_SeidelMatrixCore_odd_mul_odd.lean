-- Prove2me | solution 1 for SeidelMatrixCore.odd_mul_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:00:08.062199+00:00
-- url     : https://prove2.me/submissions/722f4a3e-39ed-4219-9f57-3101fc5ba038

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]
