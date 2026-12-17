-- Prove2me | solution 2 for Sublemma.MO.mo_369735
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:46:29.848477+00:00
-- url     : https://prove2.me/submissions/6caa6dcd-1b14-4c2c-92cd-3da7da9ae59d

import Mathlib
import Definitions.hex_be.hex_83.Def_Sublemma_Rem_mo_369735

set_option autoImplicit false

open Problem

open Problem

theorem solution :
    (∀ n : ℕ, alg n = Nat.sqrt n) ∧
    (∀ (n d : ℕ),
      Nat.sqrt (n * 100 ^ d) = Nat.floor (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d)) := by
  have hodd : ∀ k : ℕ, oddSum k = k ^ 2 := by
    intro k
    induction k with
    | zero => simp [oddSum]
    | succ k ih =>
        have hsum : oddSum (k + 1) = oddSum k + (2 * k + 1) := by
          simp [oddSum, Finset.sum_range_succ]
        calc
          oddSum (k + 1) = oddSum k + (2 * k + 1) := hsum
          _ = k ^ 2 + (2 * k + 1) := by rw [ih]
          _ = (k + 1) ^ 2 := by ring_nf
  constructor
  · intro n
    unfold alg
    refine (Nat.findGreatest_eq_iff).mpr ⟨?_, ?_, ?_⟩
    · exact Nat.sqrt_le_self n
    · intro _
      rw [hodd (Nat.sqrt n)]
      simpa [pow_two] using Nat.sqrt_le n
    · intro j hj hjn hPj
      rw [hodd j] at hPj
      have hge : Nat.sqrt n + 1 ≤ j := by omega
      have hsq : (Nat.sqrt n + 1) ^ 2 ≤ j ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul hge hge
      have hlt : n < (Nat.sqrt n + 1) ^ 2 := by
        simpa [pow_two] using Nat.lt_succ_sqrt n
      have hle : (Nat.sqrt n + 1) ^ 2 ≤ n := le_trans hsq hPj
      exact (not_lt_of_ge hle) hlt
  · intro n d
    have h100 : ∀ d : ℕ, (100 : ℕ) ^ d = (10 ^ d) ^ 2 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          calc
            (100 : ℕ) ^ (d + 1) = 100 ^ d * 100 := by rw [pow_succ]
            _ = (10 ^ d) ^ 2 * 100 := by rw [ih]
            _ = (10 ^ (d + 1)) ^ 2 := by
              rw [pow_succ (10 : ℕ) d]
              ring_nf
    have hsqrt_mul : ∀ (n m : ℕ), 0 < m →
        Nat.sqrt (n * m ^ 2) = Nat.floor (Real.sqrt (n : ℝ) * (m : ℝ)) := by
      intro n m hm
      let k := Nat.sqrt (n * m ^ 2)
      have hk_le : k * k ≤ n * m ^ 2 := by
        simpa [k] using Nat.sqrt_le (n * m ^ 2)
      have hk_lt : n * m ^ 2 < (k + 1) * (k + 1) := by
        simpa [k] using Nat.lt_succ_sqrt (n * m ^ 2)
      have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hk1 : (k : ℝ) ≤ Real.sqrt (n : ℝ) * (m : ℝ) := by
        have hk_leR : (k : ℝ) * (k : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ 2 := by
          exact_mod_cast hk_le
        have hsq : ((k : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ) * (m : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          simpa [pow_two] using hk_leR
        have hnonneg : 0 ≤ Real.sqrt (n : ℝ) * (m : ℝ) :=
          mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hmR)
        have habs : |(k : ℝ)| ≤ |Real.sqrt (n : ℝ) * (m : ℝ)| := (sq_le_sq.mp hsq)
        rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)), abs_of_nonneg hnonneg] at habs
      have hk2 : Real.sqrt (n : ℝ) * (m : ℝ) < (k : ℝ) + 1 := by
        have hk_ltR : (n : ℝ) * (m : ℝ) ^ 2 < ((k : ℝ) + 1) ^ 2 := by
          have : (n : ℝ) * (m : ℝ) ^ 2 < ((k : ℝ) + 1) * ((k : ℝ) + 1) := by
            exact_mod_cast hk_lt
          simpa [pow_two] using this
        have hsq : (Real.sqrt (n : ℝ) * (m : ℝ)) ^ 2 < ((k : ℝ) + 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          exact hk_ltR
        have hnonneg1 : 0 ≤ Real.sqrt (n : ℝ) * (m : ℝ) :=
          mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hmR)
        have hnonneg2 : 0 ≤ (k : ℝ) + 1 := by positivity
        have habs : |Real.sqrt (n : ℝ) * (m : ℝ)| < |(k : ℝ) + 1| := (sq_lt_sq.mp hsq)
        rwa [abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2] at habs
      have hnonneg : 0 ≤ Real.sqrt (n : ℝ) * (m : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hmR)
      exact ((Nat.floor_eq_iff hnonneg).mpr ⟨hk1, hk2⟩).symm
    have hm : 0 < 10 ^ d := by positivity
    have h := hsqrt_mul n (10 ^ d) hm
    rw [← h100 d] at h
    simpa [Nat.cast_pow] using h
