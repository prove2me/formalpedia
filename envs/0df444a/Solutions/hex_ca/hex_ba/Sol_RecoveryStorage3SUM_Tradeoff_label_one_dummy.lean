-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.label_one_dummy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:47:52.072131+00:00
-- url     : https://prove2.me/submissions/95d069f3-4c78-4a76-b35d-ff6874b8c5b5

import Mathlib
set_option autoImplicit false
theorem solution (p N j : ℕ) (hj : j < p) (hN : N ≤ p) :
    (Finset.range (2 * p)).filter (fun x => x % p = j) = {j, j + p} ∧
      ((Finset.range (2 * p)).filter (fun x => x % p = j ∧ x < N)).card ≤ 1 := by
  have hset : (Finset.range (2 * p)).filter (fun x => x % p = j) = {j, j + p} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxj⟩
      by_cases h : x < p
      · left; rw [Nat.mod_eq_of_lt h] at hxj; exact hxj
      · right
        have h1 : x - p < p := by omega
        have : x % p = (x - p) % p := by
          rw [← Nat.mod_eq_sub_mod (by omega)]
        rw [this, Nat.mod_eq_of_lt h1] at hxj
        omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, Nat.mod_eq_of_lt hj⟩
      · refine ⟨by omega, ?_⟩
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  refine ⟨hset, ?_⟩
  have hsub : (Finset.range (2 * p)).filter (fun x => x % p = j ∧ x < N) ⊆ {j} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hx' : x ∈ (Finset.range (2 * p)).filter (fun x => x % p = j) :=
      Finset.mem_filter.mpr ⟨hx.1, hx.2.1⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hx'
    rw [Finset.mem_singleton]
    rcases hx' with h | h
    · exact h
    · omega
  calc _ ≤ ({j} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton j
