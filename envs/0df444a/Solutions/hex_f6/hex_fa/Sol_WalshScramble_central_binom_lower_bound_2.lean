-- Prove2me | solution 2 for WalshScramble.central_binom_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:40:26.444677+00:00
-- url     : https://prove2.me/submissions/1a8bd357-3ce9-47fd-bbd7-39e89c7a9f05

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_df.hex_89.Thm_WalshScramble_central_binom_recurrence

open WalshScramble

theorem solution (m : Nat) (hm : 1 ≤ m) :
    2 ^ (2 * m) ≤ 2 * m * binom (2 * m) m := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => decide
    | succ t =>
      have hih := ih (by omega)
      have hrec := central_binom_recurrence (t + 1)
      have h1 : 2 ^ (2 * (t + 2)) = 4 * 2 ^ (2 * (t + 1)) := by
        have : 2 * (t + 2) = 2 * (t + 1) + 2 := by omega
        rw [this, Nat.pow_add]
        exact Nat.mul_comm _ _
      rw [h1]
      have hstep : 2 * (t + 2) * binom (2 * (t + 2)) (t + 2) =
                   4 * (2 * (t + 1) + 1) * binom (2 * (t + 1)) (t + 1) := by
        calc 2 * (t + 2) * binom (2 * (t + 2)) (t + 2)
            = 2 * ((t + 2) * binom (2 * (t + 2)) (t + 2)) := Nat.mul_assoc _ _ _
          _ = 2 * (2 * (2 * (t + 1) + 1) * binom (2 * (t + 1)) (t + 1)) := by rw [hrec]
          _ = 4 * (2 * (t + 1) + 1) * binom (2 * (t + 1)) (t + 1) := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hstep]
      have hle1 : 4 * 2 ^ (2 * (t + 1)) ≤ 4 * (2 * (t + 1) * binom (2 * (t + 1)) (t + 1)) :=
        Nat.mul_le_mul_left 4 hih
      have hle2 : 4 * (2 * (t + 1) * binom (2 * (t + 1)) (t + 1)) ≤
                  4 * (2 * (t + 1) + 1) * binom (2 * (t + 1)) (t + 1) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (by omega))
      exact Nat.le_trans hle1 hle2
