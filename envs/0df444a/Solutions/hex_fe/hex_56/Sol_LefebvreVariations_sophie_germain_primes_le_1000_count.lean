-- Prove2me | solution 1 for LefebvreVariations.sophie_germain_primes_le_1000_count
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T14:54:38.306319+00:00
-- url     : https://prove2.me/submissions/42772052-357b-4af7-ade0-d222a68be5a6

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card

set_option maxRecDepth 8192

theorem solution :
    {p : ℕ | Nat.Prime p ∧ p ≤ 1000 ∧ Nat.Prime (2 * p + 1)}.ncard = 37 := by
  let test (n : ℕ) := decide (2 ≤ n) && (List.range (Nat.sqrt n + 1)).all
    (fun d => decide (d < 2 ∨ n % d ≠ 0))
  have test_spec (n : ℕ) : test n = true ↔ Nat.Prime n := by
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Nat.prime_def_le_sqrt, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨hn, hall⟩
      refine ⟨hn, fun m hm hle => ?_⟩
      exact (hall m (by omega)).resolve_left (by omega)
    · rintro ⟨hn, hall⟩
      refine ⟨hn, fun m hm => ?_⟩
      by_cases h : m < 2
      · exact Or.inl h
      · exact Or.inr (hall m (by omega) (by omega))
  let S := (Finset.range 1001).filter (fun p => test p && test (2 * p + 1))
  have eqS : {p : ℕ | Nat.Prime p ∧ p ≤ 1000 ∧ Nat.Prime (2 * p + 1)} = (S : Set ℕ) := by
    ext p
    simp only [S, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Bool.and_eq_true, test_spec]
    exact ⟨fun ⟨hp, hb, hq⟩ => ⟨by omega, hp, hq⟩,
      fun ⟨hb, hp, hq⟩ => ⟨hp, by omega, hq⟩⟩
  rw [eqS, Set.ncard_coe_finset]
  dsimp only [S, test]
  decide +kernel
