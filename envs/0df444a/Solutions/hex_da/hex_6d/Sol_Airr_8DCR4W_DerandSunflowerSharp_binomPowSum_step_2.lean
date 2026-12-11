-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:35:06.3528+00:00
-- url     : https://prove2.me/submissions/ea8bbbb8-d893-44c6-95bb-0e2e3e14a068

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_25.hex_56.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_gt_zero
import Theorems.hex_a0.hex_3a.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_one_right
import Theorems.hex_04.hex_b1.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_zero_right

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (n x y : Nat) :
    ∀ k : Nat, k ≤ n →
      binomPowSum (n + 1) x y (k + 1) =
      y * binomPowSum n x y (k + 1) + x * binomPowSum n x y k := by
  intro k
  induction k with
  | zero =>
    intro _
    change (binom (n + 1) 0 * y ^ (n + 1) + binom (n + 1) 1 * x ^ 1 * y ^ (n + 1 - 1)) =
      y * (binom n 0 * y ^ n + binom n 1 * x ^ 1 * y ^ (n - 1)) + x * (binom n 0 * y ^ n)
    rw [binom_zero_right, binom_zero_right, Nat.one_mul, Nat.one_mul, Nat.pow_one]
    have hpas : binom (n + 1) 1 = binom n 0 + binom n 1 := rfl
    rw [hpas, binom_zero_right]
    have hsub1 : n + 1 - 1 = n := by omega
    rw [hsub1, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have hy1 : y ^ (n + 1) = y * y ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hterm2 : binom n 1 * x * y ^ n = y * (binom n 1 * x * y ^ (n - 1)) := by
      cases n with
      | zero =>
        simp only [binom_one_right, Nat.zero_mul, Nat.mul_zero]
      | succ m =>
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub, Nat.pow_succ y m, Nat.mul_comm (y ^ m) y,
            Nat.mul_left_comm (binom (m + 1) 1 * x) y (y ^ m)]
    rw [hy1, hterm2, Nat.mul_comm x (y ^ n)]
    omega
  | succ j ih =>
    intro hle
    have hprev := ih (by omega)
    change binomPowSum (n + 1) x y (j + 1) + binom (n + 1) (j + 2) * x ^ (j + 2) * y ^ (n + 1 - (j + 2)) =
      y * (binomPowSum n x y (j + 1) + binom n (j + 2) * x ^ (j + 2) * y ^ (n - (j + 2))) +
      x * (binomPowSum n x y j + binom n (j + 1) * x ^ (j + 1) * y ^ (n - (j + 1)))
    rw [hprev]
    have hpas : binom (n + 1) (j + 2) = binom n (j + 1) + binom n (j + 2) := rfl
    rw [hpas, Nat.add_mul, Nat.add_mul]
    have hsub1 : n + 1 - (j + 2) = n - (j + 1) := by omega
    rw [hsub1]
    have htA : binom n (j + 1) * x ^ (j + 2) * y ^ (n - (j + 1)) =
        x * (binom n (j + 1) * x ^ (j + 1) * y ^ (n - (j + 1))) := by
      rw [Nat.pow_succ x (j + 1), Nat.mul_comm (x ^ (j + 1)) x,
          ← Nat.mul_assoc (binom n (j + 1)) x, Nat.mul_comm (binom n (j + 1)) x,
          Nat.mul_assoc x (binom n (j + 1)), Nat.mul_assoc x]
    have htB : binom n (j + 2) * x ^ (j + 2) * y ^ (n - (j + 1)) =
        y * (binom n (j + 2) * x ^ (j + 2) * y ^ (n - (j + 2))) := by
      cases Nat.eq_or_lt_of_le hle with
      | inl heq =>
        have h0 : binom n (j + 2) = 0 := binom_gt_zero n (j + 2) (by omega)
        rw [h0]; simp only [Nat.zero_mul, Nat.mul_zero]
      | inr hlt =>
        have hsub : n - (j + 1) = (n - (j + 2)) + 1 := by omega
        rw [hsub, Nat.pow_succ y (n - (j + 2)),
            Nat.mul_comm (y ^ (n - (j + 2))) y,
            Nat.mul_left_comm (binom n (j + 2) * x ^ (j + 2)) y]
    rw [htA, htB, Nat.mul_add y, Nat.mul_add x]
    omega
