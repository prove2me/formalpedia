-- Prove2me | solution 1 for ChoresWMMS.large_jobs_per_machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:56:17.125548+00:00
-- url     : https://prove2.me/submissions/785fc293-3961-4cd3-a587-c0d47ebbb49a

import Mathlib

open Finset

theorem solution {M : Type} (S : Finset M) (p : M → ℝ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (hlarge : ∀ e ∈ S, ε * C < p e) (hfit : ∑ e ∈ S, p e ≤ C) :
    (S.card : ℝ) * ε < 1 ∧ S.card ≤ ⌊1 / ε⌋₊ := by
  have h1 : (S.card : ℝ) * ε < 1 := by
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    · have hlt : ∑ e ∈ S, ε * C < ∑ e ∈ S, p e := sum_lt_sum_of_nonempty h hlarge
      rw [sum_const, nsmul_eq_mul] at hlt
      have : (S.card : ℝ) * ε * C < 1 * C := by nlinarith
      exact lt_of_mul_lt_mul_right this (le_of_lt hC)
  refine ⟨h1, ?_⟩
  apply Nat.le_floor
  rw [le_div_iff₀ hε]
  exact le_of_lt h1
