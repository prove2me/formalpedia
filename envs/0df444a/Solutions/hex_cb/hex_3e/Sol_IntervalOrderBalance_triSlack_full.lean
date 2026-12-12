-- Prove2me | solution 1 for IntervalOrderBalance.triSlack_full
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:23:38.753265+00:00
-- url     : https://prove2.me/submissions/ed90af72-1885-485f-805c-9e5b56bfa20e

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (m a0 : Nat) : triSlack m a0 m = m * (m - 1) * a0 := by
  suffices h : ∀ k ≤ m, triSlack m a0 k = k * (2 * m - k - 1) * a0 by
    have hm := h m (Nat.le_refl m)
    have heq : 2 * m - m - 1 = m - 1 := by omega
    rw [heq] at hm
    exact hm
  intro k
  induction k with
  | zero => intro _; simp [triSlack]
  | succ k ih =>
    intro hk
    simp only [triSlack]
    rw [ih (Nat.le_of_succ_le hk)]
    have hcoeff : k * (2 * m - k - 1) + 2 * (m - 1 - k) = (k + 1) * (2 * m - (k + 1) - 1) := by
      have h1 : 2 * m - k - 1 = (2 * m - (k + 1) - 1) + 1 := by omega
      have h2 : 2 * (m - 1 - k) = (2 * m - (k + 1) - 1) - k := by omega
      have h3 : k ≤ 2 * m - (k + 1) - 1 := by omega
      rw [h1, Nat.mul_add, Nat.mul_one, h2, Nat.add_mul, Nat.one_mul]
      omega
    rw [← Nat.add_mul, hcoeff]
