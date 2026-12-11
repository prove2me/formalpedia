-- Prove2me | solution 1 for Airr_911T00.pow2_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:44:09.098653+00:00
-- url     : https://prove2.me/submissions/86789498-cff2-4087-9507-8ae396c05e07

import Mathlib.Tactic

theorem solution (d : Nat) (hd : 2 ≤ d) : 4 ≤ 2 ^ d := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
