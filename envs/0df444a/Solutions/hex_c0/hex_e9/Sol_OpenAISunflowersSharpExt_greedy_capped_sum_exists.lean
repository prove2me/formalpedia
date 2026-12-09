-- Prove2me | solution 1 for OpenAISunflowersSharpExt.greedy_capped_sum_exists
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:07:28.140469+00:00
-- url     : https://prove2.me/submissions/d493326a-8ee6-4fc6-bd5d-1e874ecabddb

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (m q : Nat) :
    ∀ S : Nat, S ≤ m * (q - 1) →
      ∃ xs : List Nat, xs.length = m ∧ (∀ x ∈ xs, x ≤ q - 1) ∧ sumNat xs = S := by
  induction m with
  | zero =>
    intro S hS
    have hS0 : S = 0 := by omega
    refine ⟨[], rfl, ?_, by rw [hS0]; rfl⟩
    intro x hx; cases hx
  | succ m ih =>
    intro S hS
    let take := min (q - 1) S
    let rem := S - take
    have htake_le_q : take ≤ q - 1 := Nat.min_le_left _ _
    have htake_le_S : take ≤ S := Nat.min_le_right _ _
    have hrem_le : rem ≤ m * (q - 1) := by
      have hmul : (m + 1) * (q - 1) = m * (q - 1) + (q - 1) := Nat.succ_mul m (q - 1)
      by_cases hle : S ≤ q - 1
      · have : take = S := Nat.min_eq_right hle
        omega
      · have : take = q - 1 := Nat.min_eq_left (by omega)
        omega
    rcases ih rem hrem_le with ⟨xs, hlen, hbd, hsum⟩
    refine ⟨take :: xs, by simp [hlen], ?_, ?_⟩
    · intro x hx
      cases hx with
      | head => exact htake_le_q
      | tail _ hmem => exact hbd x hmem
    · change take + sumNat xs = S
      omega
