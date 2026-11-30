-- Prove2me | solution 1 for LefebvreVariations.polignac_ten_pairs_of_le_100
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T14:54:39.824882+00:00
-- url     : https://prove2.me/submissions/41551f63-1af4-4e51-8383-787f69dd13eb

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even

set_option maxRecDepth 8192

theorem solution (k : ℕ) (hk : 0 < k) (hk2 : Even k) (hle : k ≤ 100) :
    ∃ S : Finset ℕ, 10 ≤ S.card ∧ ∀ p ∈ S, Nat.Prime p ∧ Nat.Prime (p + k) := by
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
  let pairs (d : ℕ) := (Finset.range 220).filter (fun p => test p && test (p + d))
  have hcount : ∀ j : Fin 50, 10 ≤ (pairs (2 * (j.val + 1))).card := by
    dsimp only [pairs, test]
    decide +kernel
  obtain ⟨r, hr⟩ := hk2
  let j : Fin 50 := ⟨r - 1, by omega⟩
  have hj : 2 * (j.val + 1) = k := by dsimp [j]; omega
  refine ⟨pairs k, hj ▸ hcount j, ?_⟩
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  simpa only [Bool.and_eq_true, test_spec] using h
