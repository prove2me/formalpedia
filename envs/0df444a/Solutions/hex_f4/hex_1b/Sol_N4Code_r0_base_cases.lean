-- Prove2me | solution 1 for N4Code.r0_base_cases
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T14:43:14.295295+00:00
-- url     : https://prove2.me/submissions/a9d9e2c5-1e06-4a89-b422-1dfe45482ef9

import Mathlib.Data.Nat.Basic

theorem solution {A B C k : ℕ} (hk : 2 ≤ k) (hord : C ≤ B ∧ B ≤ A)
    (hsum : A + B + C = k + 1 + k + (k - 1)) (hsp : A - C ≤ 3) :
    (A = k ∧ B = k ∧ C = k) ∨ (A = k + 1 ∧ B = k ∧ C = k - 1) ∨
      (A = k + 1 ∧ B = k + 1 ∧ C = k - 2) ∨ (A = k + 2 ∧ B = k - 1 ∧ C = k - 1) := by
  omega
