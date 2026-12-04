-- Prove2me | solution 1 for Euler1737.exp_one_irrational
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:05:26.521038+00:00
-- url     : https://prove2.me/submissions/47c0eff3-16aa-4220-af30-3f8eb10ec4a0

import Mathlib

open Finset

namespace EulerSolE

/-- `n! Σ_{k ≤ n} 1/k!` is the integer `Σ_{k ≤ n} n!/k!`. -/
lemma factorial_mul_partial_sum (n : ℕ) :
    (n.factorial : ℝ) * ∑ k ∈ range (n + 1), 1 / (k.factorial : ℝ) =
      ((∑ k ∈ range (n + 1), n.factorial / k.factorial : ℕ) : ℝ) := by
  rw [mul_sum]; push_cast
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hk') (by positivity)]
  ring

/-- For `n ≥ 1`, `n! e` lies strictly between two consecutive integers. -/
lemma factorial_mul_exp_one_bounds (n : ℕ) (hn : 1 ≤ n) :
    ((∑ k ∈ range (n + 1), n.factorial / k.factorial : ℕ) : ℝ) < n.factorial * Real.exp 1 ∧
      (n.factorial : ℝ) * Real.exp 1 < ((∑ k ∈ range (n + 1), n.factorial / k.factorial : ℕ) : ℝ) + 1 := by
  rw [← factorial_mul_partial_sum]
  set S := ∑ k ∈ range (n + 1), 1 / (k.factorial : ℝ) with hS
  have hfpos : (0 : ℝ) < n.factorial := by positivity
  have hS' : S = ∑ m ∈ range (n + 1), (1 : ℝ) ^ m / m.factorial := by simp [hS]
  have hlow : S < Real.exp 1 := by
    have h1 := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (n + 2)
    rw [sum_range_succ] at h1
    have : (0 : ℝ) < 1 ^ (n + 1) / ((n + 1).factorial : ℝ) := by positivity
    rw [← hS'] at h1; linarith
  have hup := Real.exp_bound (x := 1) (by simp) (n := n + 1) (by omega)
  rw [← hS', abs_of_pos (by linarith), abs_one, one_pow, one_mul] at hup
  refine ⟨by nlinarith, ?_⟩
  have hfs : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
  have key : (n.factorial : ℝ) * ((n + 1).succ / ((n + 1).factorial * (n + 1))) < 1 := by
    rw [hfs]; push_cast
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [mul_div_assoc', div_lt_one (by positivity)]
    nlinarith
  have := mul_le_mul_of_nonneg_left hup hfpos.le
  push_cast at this key
  linarith

end EulerSolE

open EulerSolE in
theorem solution : Irrational (Real.exp 1) := by
  rw [irrational_iff_ne_rational]
  intro a b hb h
  set n := b.natAbs with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb)
  have hdvd : b ∣ (n.factorial : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs]; simpa [← hn] using Nat.dvd_factorial (by omega) le_rfl
  obtain ⟨c, hc⟩ := hdvd
  have hint : (n.factorial : ℝ) * Real.exp 1 = ((a * c : ℤ) : ℝ) := by
    rw [h]
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have : (n.factorial : ℝ) = (b : ℝ) * c := by exact_mod_cast hc
    rw [this]; push_cast; field_simp
  obtain ⟨hl, hu⟩ := factorial_mul_exp_one_bounds n hn1
  rw [hint] at hl hu
  set S := (∑ k ∈ range (n + 1), n.factorial / k.factorial : ℕ)
  have h1 : (S : ℤ) < a * c := by exact_mod_cast hl
  have h2 : a * c < (S : ℤ) + 1 := by exact_mod_cast hu
  omega

