-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.fact_le_fact_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:00:47.193251+00:00
-- url     : https://prove2.me/submissions/590ca33e-e8e8-4351-9189-cb7f04da15ba

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (m : Nat) :
    ∀ d : Nat, fact (m + d) ≤ fact m * (m + d) ^ d := by
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_refl _
  | succ k ih =>
    have hdef : fact (m + (k + 1)) = (m + (k + 1)) * fact (m + k) := rfl
    rw [hdef]
    have hstep1 := Nat.mul_le_mul_left (m + (k + 1)) ih
    have hbase : (m + k) ^ k ≤ (m + (k + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    have hstep3 := Nat.mul_le_mul_left (m + (k + 1)) (Nat.mul_le_mul_left (fact m) hbase)
    have hnorm : (m + (k + 1)) * (fact m * (m + (k + 1)) ^ k) = fact m * (m + (k + 1)) ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (m + (k + 1)) ((m + (k + 1)) ^ k)]
    rw [hnorm] at hstep3
    exact Nat.le_trans hstep1 hstep3
