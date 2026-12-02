-- Prove2me | solution 1 for Erdos1950.covering_systems
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:36:30.321395+00:00
-- url     : https://prove2.me/submissions/f3585e55-2451-4843-9d53-73fc4e32a01f

import Definitions.hex_41.hex_b5.Def_Erdos1950_Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open Erdos1950

theorem solution :
    (∀ n : ℤ, n % 2 = 0 ∨ n % 3 = 0 ∨ n % 4 = 1 ∨ n % 6 = 5 ∨ n % 12 = 7) ∧
    (∀ n : ℤ, n % 3 = 0 ∨ n % 4 = 0 ∨ n % 5 = 0 ∨ n % 6 = 1 ∨ n % 8 = 6 ∨ n % 10 = 3 ∨
      n % 12 = 5 ∨ n % 15 = 11 ∨ n % 20 = 7 ∨ n % 24 = 10 ∨ n % 30 = 2 ∨ n % 40 = 34 ∨
      n % 60 = 59 ∨ n % 120 = 98) := by
  constructor
  · intro n
    have h := Int.emod_emod_of_dvd n (show (2 : ℤ) ∣ 12 by norm_num)
    have h3 := Int.emod_emod_of_dvd n (show (3 : ℤ) ∣ 12 by norm_num)
    have h4 := Int.emod_emod_of_dvd n (show (4 : ℤ) ∣ 12 by norm_num)
    have h6 := Int.emod_emod_of_dvd n (show (6 : ℤ) ∣ 12 by norm_num)
    have h0 : 0 ≤ n % 12 := Int.emod_nonneg _ (by norm_num)
    have h1 : n % 12 < 12 := Int.emod_lt_of_pos _ (by norm_num)
    rw [← h, ← h3, ← h4, ← h6]
    generalize n % 12 = r at h0 h1 ⊢
    interval_cases r <;> decide
  · intro n
    have e : ∀ m : ℤ, m ∣ 120 → n % m = n % 120 % m := fun m hm =>
      (Int.emod_emod_of_dvd n hm).symm
    rw [e 3 (by norm_num), e 4 (by norm_num), e 5 (by norm_num), e 6 (by norm_num),
      e 8 (by norm_num), e 10 (by norm_num), e 12 (by norm_num), e 15 (by norm_num),
      e 20 (by norm_num), e 24 (by norm_num), e 30 (by norm_num), e 40 (by norm_num),
      e 60 (by norm_num)]
    have h0 : 0 ≤ n % 120 := Int.emod_nonneg _ (by norm_num)
    have h1 : n % 120 < 120 := Int.emod_lt_of_pos _ (by norm_num)
    generalize n % 120 = r at h0 h1 ⊢
    interval_cases r <;> decide
