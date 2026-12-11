-- Prove2me | solution 1 for LogConcaveBarriers.convex_body_chebyshev_margin_all_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:41:20.049462+00:00
-- url     : https://prove2.me/submissions/7c484031-6a34-4894-8114-70c98e84aeec

import Theorems.hex_23.hex_eb.Thm_LogConcaveBarriers_pow_add_one_ge_two_terms

open LogConcaveBarriers

theorem solution (k : Nat) (hk : 2 ≤ k) :
    2 * k ^ k < (k + 1) ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      have hsub := pow_add_one_ge_two_terms (r + 2) r
      have hmul : (r + 3) ^ (r + 2) = (r + 3) ^ (r + 1) * (r + 3) := rfl
      have h1 : (r + 3) ^ (r + 1) * (r + 3) ≥ ((r + 2) ^ (r + 1) + (r + 1) * (r + 2) ^ r) * (r + 3) :=
        Nat.mul_le_mul_right (r + 3) hsub
      have hpow_pos : 0 < (r + 2) ^ r := Nat.pow_pos (by omega)
      have hexp : ((r + 2) ^ (r + 1) + (r + 1) * (r + 2) ^ r) * (r + 3) =
                  (r + 2) ^ r * ((2 * r + 3) * (r + 3)) := by
        have e1 : (r + 2) ^ (r + 1) = (r + 2) ^ r * (r + 2) := rfl
        have c1 : (r + 1) * (r + 2) ^ r = (r + 2) ^ r * (r + 1) := Nat.mul_comm _ _
        rw [e1, c1, ← Nat.mul_add, Nat.mul_assoc]
        have c2 : (r + 2) + (r + 1) = 2 * r + 3 := by omega
        rw [c2]
      have hlhs : 2 * (r + 2) ^ (r + 2) = (r + 2) ^ r * (2 * ((r + 2) * (r + 2))) := by
        have e1 : (r + 2) ^ (r + 2) = (r + 2) ^ r * (r + 2) * (r + 2) := rfl
        rw [e1]
        ac_rfl
      have hcoef : 2 * ((r + 2) * (r + 2)) < (2 * r + 3) * (r + 3) := by
        simp only [Nat.add_mul, Nat.mul_add]
        have hm : 2 * r * r = 2 * (r * r) := by ac_rfl
        have hm2 : 2 * (r * r + r * 2 + (2 * r + 4)) = 2 * (r * r) + 8 * r + 8 := by omega
        have hm3 : 2 * r * r + 2 * r * 3 + (3 * r + 9) = 2 * (r * r) + 9 * r + 9 := by
          rw [hm]; omega
        omega
      have hlt : (r + 2) ^ r * (2 * ((r + 2) * (r + 2))) < (r + 2) ^ r * ((2 * r + 3) * (r + 3)) :=
        Nat.mul_lt_mul_of_pos_left hcoef hpow_pos
      have heq_goal : (r + 1 + 1) = r + 2 := rfl
      rw [heq_goal]
      have heq_goal2 : (r + 2 + 1) = r + 3 := rfl
      rw [heq_goal2, hmul]
      omega
