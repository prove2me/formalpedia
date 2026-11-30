-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.heavy_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:47:10.822066+00:00
-- url     : https://prove2.me/submissions/813c9337-3d1c-46d5-b49a-35d1d6147dc1

import Mathlib

set_option autoImplicit false

theorem solution (A B H : Finset ℤ) (M : ℕ)
    (hH : ∀ s ∈ H, M ≤ (A.filter (fun a => s - a ∈ B)).card) :
    H.card * M ≤ A.card * B.card := by
  have hsum : ∑ s ∈ H, (A.filter (fun a => s - a ∈ B)).card ≤ A.card * B.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ a ∈ A, ∑ s ∈ H, (if s - a ∈ B then 1 else 0)
        = ∑ a ∈ A, (H.filter (fun s => s - a ∈ B)).card := by
          simp_rw [Finset.card_filter]
      _ ≤ ∑ a ∈ A, B.card := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.card_le_card_of_injOn (fun s => s - a)
          · intro s hs
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs
            exact hs.2
          · intro x _ y _ h
            simp only at h
            linarith
      _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
  calc H.card * M = ∑ _s ∈ H, M := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ s ∈ H, (A.filter (fun a => s - a ∈ B)).card := Finset.sum_le_sum hH
    _ ≤ A.card * B.card := hsum
