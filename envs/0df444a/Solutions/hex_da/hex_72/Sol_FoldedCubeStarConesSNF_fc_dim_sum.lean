-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_dim_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:15:19.427604+00:00
-- url     : https://prove2.me/submissions/aaae0b45-34b0-4641-9018-58eaa4648da9

import Mathlib.Tactic

theorem solution (a d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    25 ≤ a + 2 ^ d * (m + 1) := by
  have h8 : 8 ≤ 2 ^ d := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  nlinarith
