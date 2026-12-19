-- Prove2me | solution 1 for erdos825_climb
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T03:32:07.680671+00:00
-- url     : https://prove2.me/submissions/95c65a24-e1a4-4fed-81eb-e0d6d20161c9

import Mathlib

open Finset

theorem solution (D : Finset ℕ) (E F t : ℕ)
    (h : ∀ k ≤ F, ∃ T ⊆ D, ∑ x ∈ T, x = E + k) (ht : t ∉ D) (htF : t ≤ F + 1) :
    ∀ k ≤ F + t, ∃ T ⊆ insert t D, ∑ x ∈ T, x = E + k := by
  intro k hk
  by_cases hkF : k ≤ F
  · obtain ⟨T, hT, hs⟩ := h k hkF
    exact ⟨T, hT.trans (subset_insert t D), hs⟩
  · push_neg at hkF
    obtain ⟨T, hT, hs⟩ := h (k - t) (by omega)
    have htT : t ∉ T := fun hm => ht (hT hm)
    refine ⟨insert t T, insert_subset_insert t hT, ?_⟩
    rw [sum_insert htT, hs]
    omega
