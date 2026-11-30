-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.prime_range_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:14:46.841251+00:00
-- url     : https://prove2.me/submissions/f2978fd2-fc47-4a47-9212-bc07450f07c2

import Mathlib
set_option autoImplicit false
theorem solution (X : ℝ) (hX : 1 < X) : ∃ p : ℕ, p.Prime ∧ X ≤ p ∧ (p : ℝ) < 2 * X := by
  set m : ℕ := ⌈X⌉₊ - 1 with hm
  have hceil : X ≤ ⌈X⌉₊ := Nat.le_ceil X
  have hceil2 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc1 : 2 ≤ ⌈X⌉₊ := by
    have : (1 : ℝ) < ⌈X⌉₊ := lt_of_lt_of_le hX hceil
    exact_mod_cast this
  have hm0 : m ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul m hm0
  have hmc : (m : ℝ) + 1 = ⌈X⌉₊ := by
    rw [hm]; push_cast [Nat.one_le_iff_ne_zero.mpr (by omega : ⌈X⌉₊ ≠ 0)]; ring
  refine ⟨p, hp, ?_, ?_⟩
  · have : (m : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith
  · have h1 : (p : ℝ) ≤ 2 * m := by exact_mod_cast hle
    linarith
