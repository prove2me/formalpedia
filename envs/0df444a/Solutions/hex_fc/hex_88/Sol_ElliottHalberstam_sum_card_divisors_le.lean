-- Prove2me | solution 1 for ElliottHalberstam.sum_card_divisors_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:55.073819+00:00
-- url     : https://prove2.me/submissions/ce7d8463-69b2-430b-b55f-df65db06f308

import Mathlib

open Finset
theorem solution (N : ℕ) :
    ((∑ u ∈ Icc 1 N, #u.divisors : ℕ) : ℝ) ≤ N * (1 + Real.log N) := by
  have h1 : ∑ u ∈ Icc 1 N, #u.divisors ≤ ∑ e ∈ Icc 1 N, N / e := by
    calc ∑ u ∈ Icc 1 N, #u.divisors
        ≤ ∑ u ∈ Icc 1 N, #{e ∈ Icc 1 N | e ∣ u} := by
          refine sum_le_sum fun u hu ↦ card_le_card fun e he ↦ ?_
          rw [Nat.mem_divisors] at he
          rw [mem_Icc] at hu
          have := Nat.le_of_dvd (by omega) he.1
          exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos he.1 (by omega), by omega⟩, he.1⟩
      _ = ∑ e ∈ Icc 1 N, #{u ∈ Icc 1 N | e ∣ u} :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ = ∑ e ∈ Icc 1 N, N / e := by
          refine sum_congr rfl fun e _ ↦ ?_
          rw [← Nat.Ioc_filter_dvd_card_eq_div N e]
          rfl
  calc ((∑ u ∈ Icc 1 N, #u.divisors : ℕ) : ℝ) ≤ ((∑ e ∈ Icc 1 N, N / e : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ e ∈ Icc 1 N, (N : ℝ) * (e : ℝ)⁻¹ := by
        push_cast
        exact sum_le_sum fun e _ ↦ by rw [← div_eq_mul_inv]; exact Nat.cast_div_le
    _ = N * (harmonic N : ℝ) := by
        rw [← mul_sum, harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ N * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg _)
