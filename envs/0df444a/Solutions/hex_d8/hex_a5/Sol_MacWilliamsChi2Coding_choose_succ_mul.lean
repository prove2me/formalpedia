-- Prove2me | solution 1 for MacWilliamsChi2Coding.choose_succ_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:37:09.954368+00:00
-- url     : https://prove2.me/submissions/05f3cfc8-b695-4c3a-bbe3-2281a4d06f0a

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_3a.hex_c2.Thm_MacWilliamsChi2Coding_choose_one_right
import Theorems.hex_63.hex_ff.Thm_MacWilliamsChi2Coding_choose_zero_right

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ m => simp [choose]
  | succ m ih =>
    cases k with
    | zero =>
      simp [choose, choose_zero_right, choose_one_right]
      omega
    | succ r =>
      have h1 := ih r
      have h2 := ih (r + 1)
      have hdef : choose (m + 1 + 1) (r + 1 + 1) =
          choose (m + 1) (r + 1) + choose (m + 1) (r + 1 + 1) := rfl
      have hdef2 : choose (m + 1) (r + 1) = choose m r + choose m (r + 1) := rfl
      rw [hdef]
      have hL : (r + 1 + 1) * (choose (m + 1) (r + 1) + choose (m + 1) (r + 1 + 1)) =
          (r + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1)
          + (r + 1 + 1) * choose (m + 1) (r + 1 + 1) := by
        rw [Nat.mul_add]
        have ha : (r + 1 + 1) * choose (m + 1) (r + 1) =
            (r + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1) := by
          rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
        omega
      have hR : (m + 1 + 1) * choose (m + 1) (r + 1) =
          (m + 1) * choose m r + (m + 1) * choose m (r + 1) + choose (m + 1) (r + 1) := by
        have ha : (m + 1 + 1) * choose (m + 1) (r + 1) =
            (m + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1) := by
          rw [Nat.add_mul (m + 1) 1, Nat.one_mul]
        rw [ha, hdef2, Nat.mul_add]
      rw [hL, hR, h1, h2]
      omega
