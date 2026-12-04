-- Prove2me | solution 1 for LefebvreLemmas.comb_sum_choose_mul_choose_eq_choose_mul_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:37:32.820634+00:00
-- url     : https://prove2.me/submissions/ea3514ea-090a-4266-bb2d-08149022c74a

import Mathlib

set_option autoImplicit false
theorem solution (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * k.choose m = n.choose m * 2 ^ (n - m) := by
  by_cases hm : m ≤ n
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show m+t+1 = m+(t+1) by omega, Finset.sum_range_add]
    have hz : (∑ k ∈ Finset.range m, (m+t).choose k * k.choose m) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), mul_zero]
    rw [hz, zero_add]
    simp only [Nat.add_sub_cancel_left]
    rw [← Nat.sum_range_choose t, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simpa using Nat.choose_mul (n := m+t) (k := m+i) (s := m) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (show n < m by omega), zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    rw [Nat.choose_eq_zero_of_lt (show k < m by omega), mul_zero]
