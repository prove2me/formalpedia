-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_19_four_two_block
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:29:41.95132+00:00
-- url     : https://prove2.me/submissions/1756b40b-17fb-44f0-a893-f84ab8d1270d

import Mathlib

set_option autoImplicit false

open Finset

theorem solution (c₀₀ c₀₁ c₁₀ c₁₁ : ℂ) (h₀₁ : c₀₁ ≠ 0) (h₁₁ : c₁₁ ≠ 0) (Φ : Finset ℂ) :
    (Φ.filter (fun s => c₀₀ - s * c₀₁ = 0 ∨ c₁₀ - s * c₁₁ = 0)).card ≤ 2 ∧
    (3 ≤ Φ.card → ∃ s ∈ Φ, c₀₀ - s * c₀₁ ≠ 0 ∧ c₁₀ - s * c₁₁ ≠ 0) := by
  classical
  have hsub : Φ.filter (fun s => c₀₀ - s * c₀₁ = 0 ∨ c₁₀ - s * c₁₁ = 0) ⊆
      {c₀₀ / c₀₁, c₁₀ / c₁₁} := by
    intro s hs
    simp only [mem_filter] at hs
    simp only [mem_insert, mem_singleton]
    rcases hs.2 with h | h
    · left; field_simp; linear_combination -h
    · right; field_simp; linear_combination -h
  have hle : (Φ.filter (fun s => c₀₀ - s * c₀₁ = 0 ∨ c₁₀ - s * c₁₁ = 0)).card ≤ 2 :=
    (card_le_card hsub).trans (card_insert_le _ _)
  refine ⟨hle, fun hΦ => ?_⟩
  by_contra hno
  push_neg at hno
  have : Φ.filter (fun s => c₀₀ - s * c₀₁ = 0 ∨ c₁₀ - s * c₁₁ = 0) = Φ := by
    apply filter_true_of_mem
    intro s hs
    by_cases h : c₀₀ - s * c₀₁ = 0
    · exact Or.inl h
    · exact Or.inr (hno s hs h)
  rw [this] at hle
  omega
