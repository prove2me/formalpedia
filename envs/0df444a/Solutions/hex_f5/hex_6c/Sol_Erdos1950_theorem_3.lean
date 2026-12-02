-- Prove2me | solution 1 for Erdos1950.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:36:29.592143+00:00
-- url     : https://prove2.me/submissions/acd4dc8e-baf2-4644-a89a-ea03ce17eae9

import Definitions.hex_41.hex_b5.Def_Erdos1950_Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open Erdos1950

namespace Erdos1950Work

/-- `M = 2·3·5·7·13·17·241`. -/
abbrev M : ℕ := 11184810

/-- Period 24 of `2^k` modulo `M` for `k ≥ 1`. -/
theorem pow_add_24 (j : ℕ) (hj : 1 ≤ j) : 2 ^ (j + 24) ≡ 2 ^ j [MOD M] := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h : 2 ^ (i + 1 + 24) = 2 ^ (i + 1) + 2 ^ i * 33554430 := by ring
  rw [h]
  have hd : M ∣ 2 ^ i * 33554430 := Dvd.dvd.mul_left (by norm_num) _
  exact (Nat.modEq_iff_dvd' (by omega)).2 (by simpa using hd) |>.symm

/-- Every `k` has a representative `s ≤ 24` with the same residue mod 24 and the same
value of `2^k` mod `M`. -/
theorem pow_reduce (k : ℕ) : ∃ s : ℕ, s ≤ 24 ∧ s % 24 = k % 24 ∧ 2 ^ k ≡ 2 ^ s [MOD M] := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ 24
    · exact ⟨k, hk, rfl, rfl⟩
    · obtain ⟨s, hs, hsm, hpow⟩ := ih (k - 24) (by omega)
      refine ⟨s, hs, by omega, ?_⟩
      have := pow_add_24 (k - 24) (by omega)
      rw [show k - 24 + 24 = k by omega] at this
      exact this.trans hpow

/-- The finite check behind Theorem 3, over the representatives `s ≤ 24`. -/
theorem table : ∀ s < 25, ∃ q ∈ ([3, 5, 7, 13, 17, 241] : List ℕ),
    2 ^ s % q = 7629217 % q ∧ (2 ^ s + q) % M ≠ 7629217 % M := by
  decide

end Erdos1950Work

open Erdos1950Work

theorem solution :
    ∃ a d : ℕ, 0 < d ∧ (∀ m : ℕ, Odd (a + d * m)) ∧
      ∀ m k p : ℕ, p.Prime → a + d * m ≠ 2 ^ k + p := by
  refine ⟨7629217, M, by norm_num, ?_, ?_⟩
  · intro m
    have : Even (M * m) := Even.mul_right (by decide) m
    exact Odd.add_even (by decide) this
  · intro m k p hp heq
    obtain ⟨s, hs, -, hpow⟩ := pow_reduce k
    obtain ⟨q, hqmem, hq1, hq2⟩ := table s (by omega)
    have hqs : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 17 ∨ q = 241 := by simpa using hqmem
    have hqM : q ∣ M := by rcases hqs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hqP : q.Prime := by rcases hqs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    -- reduce `heq` modulo `q`: `p + 2^k ≡ 2^k`, so `q ∣ p`
    have hmodq : 7629217 + M * m ≡ 2 ^ k + p [MOD q] := by rw [heq]
    have hleft : 7629217 + M * m ≡ 2 ^ k [MOD q] := by
      have h1 : 7629217 + M * m ≡ 7629217 [MOD q] := by
        have : M * m ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right hqM m)
        simpa using (Nat.ModEq.add_left 7629217 this)
      exact h1.trans ((hpow.of_dvd hqM).trans (show 2 ^ s ≡ 7629217 [MOD q] from hq1)).symm
    have hp0 : 2 ^ k + p ≡ 2 ^ k + 0 [MOD q] := by simpa using hmodq.symm.trans hleft
    have hqp : q ∣ p := Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ hp0)
    have hpq : p = q := ((Nat.prime_dvd_prime_iff_eq hqP hp).1 hqp).symm
    subst hpq
    -- reduce modulo `M`: `2^s + p ≡ 7629217`
    have hM : 2 ^ s + p ≡ 7629217 [MOD M] := by
      have h1 : 2 ^ k + p ≡ 7629217 [MOD M] := by
        rw [← heq]
        have : M * m ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_right M m)
        have h2 := Nat.ModEq.add_left 7629217 this
        rwa [add_zero] at h2
      exact (hpow.symm.add_right p).trans h1
    exact hq2 hM
