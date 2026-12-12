-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.central_binomial_double
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:40:43.897477+00:00
-- url     : https://prove2.me/submissions/602ef523-8b55-4eab-b99d-32c0daa8ac20

import Mathlib
import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem binom_eq_choose_aux : ∀ n k : Nat, binom n k = n.choose k
  | n, 0 => by simp [binom]
  | 0, k+1 => by simp [binom]
  | n+1, k+1 => by
      rw [binom, Nat.choose_succ_succ, binom_eq_choose_aux n k, binom_eq_choose_aux n (k+1)]

theorem sumBinom_eq_aux (m : Nat) : ∀ b, sumBinom m b = ∑ i ∈ Finset.range (b+1), m.choose i
  | 0 => by simp [sumBinom, binom_eq_choose_aux]
  | b+1 => by rw [sumBinom, sumBinom_eq_aux m b, binom_eq_choose_aux, Finset.sum_range_succ _ (b+1)]

theorem solution (r : Nat) (hr : r ≥ 1) :
    binom (2 * r) r = 2 * binom (2 * r - 1) (r - 1) := by
  simp only [binom_eq_choose_aux]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r-1, by omega⟩
  have h := Nat.succ_mul_centralBinom_succ s
  have e : 2 * (s+1) - 1 = 2*s+1 := by omega
  rw [e]
  simp only [Nat.add_sub_cancel]
  have := Nat.choose_succ_succ (2*s+1) s
  have h2 : (2*s+1).choose (s+1) = (2*s+1).choose s := by
    have := Nat.choose_symm_half s
    simpa using this
  have h3 : (2*(s+1)).choose (s+1) = (2*s+1).choose s + (2*s+1).choose (s+1) := by
    have : 2*(s+1) = (2*s+1)+1 := by ring
    rw [this, Nat.choose_succ_succ]
  omega
