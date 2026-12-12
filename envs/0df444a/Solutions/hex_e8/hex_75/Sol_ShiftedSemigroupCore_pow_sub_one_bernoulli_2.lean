-- Prove2me | solution 2 for ShiftedSemigroupCore.pow_sub_one_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:05:47.392545+00:00
-- url     : https://prove2.me/submissions/9d0e3a42-dd86-4151-aea9-fcf90a3ab8f3

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (d : Nat) (hd : 1 ≤ d) : ∀ k : Nat, 1 ≤ k →
    d ^ k ≤ (d - 1) ^ k + k * d ^ (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp; omega
    | succ k =>
      have hih := ih (by omega)
      have hk_sub : k + 1 - 1 = k := by omega
      rw [hk_sub] at hih
      have hmul1 : d ^ (k + 1) * (d - 1) ≤ ((d - 1) ^ (k + 1) + (k + 1) * d ^ k) * (d - 1) :=
        Nat.mul_le_mul_right (d - 1) hih
      have hd_split : d ^ (k + 2) = d ^ (k + 1) * (d - 1) + d ^ (k + 1) := by
        have h := Nat.mul_add (d ^ (k + 1)) (d - 1) 1
        have hd1 : d - 1 + 1 = d := by omega
        rw [hd1, Nat.mul_one] at h
        exact h
      have hterm_le : (k + 1) * d ^ k * (d - 1) ≤ (k + 1) * d ^ (k + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left (k + 1) (Nat.mul_le_mul_left (d ^ k) (by omega))
      have hpow_step : (d - 1) ^ (k + 1) * (d - 1) = (d - 1) ^ (k + 2) := rfl
      rw [Nat.add_mul, hpow_step] at hmul1
      have hcomb : (k + 1) * d ^ (k + 1) + d ^ (k + 1) = (k + 2) * d ^ (k + 1) :=
        (Nat.succ_mul (k + 1) (d ^ (k + 1))).symm
      have hsub : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub]
      have hg1 : d ^ (k + 1 + 1) = d ^ (k + 2) := rfl
      have hg2 : (d - 1) ^ (k + 1 + 1) = (d - 1) ^ (k + 2) := rfl
      have hg3 : (k + 1 + 1) * d ^ (k + 1) = (k + 2) * d ^ (k + 1) := rfl
      rw [hg1, hg2, hg3]
      omega
