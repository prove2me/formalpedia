-- Prove2me | solution 1 for QCircuitGrowth.eq_13
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T09:22:04.599833+00:00
-- url     : https://prove2.me/submissions/7829b6b6-5a62-44e7-971b-a3a2bfcb6cd3

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_50.hex_26.Def_QCircuitGrowth_Discrete

open QCircuitGrowth

/-! Solution to `QCircuitGrowth.eq_13` (Zhi Li, arXiv:2205.05668v1, Eq. (13), corrected indexing).
Word length is subadditive under products (concatenate two words), and the walk splits as
`walk h (k₁ + k₂) = walk h k₁ * walkSegment h k₁ k₂` (`List.ofFn_add`). No reused code. -/

lemma qcg_wordLength_mul_le {G : Type*} [Monoid G] (S : Set G) (x y : G) :
    wordLength S (x * y) ≤ wordLength S x + wordLength S y := by
  unfold wordLength
  rw [ENat.iInf_add]
  refine le_iInf fun l₁ => ?_
  rw [ENat.iInf_add]
  refine le_iInf fun hl₁ => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun l₂ => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun hl₂ => ?_
  refine (iInf₂_le (l₁ ++ l₂) ⟨?_, ?_⟩).trans ?_
  · simp
  · intro s hs
    rcases List.mem_append.1 hs with h | h
    · exact hl₁.1 s h
    · exact hl₂.1 s h
  · rw [List.prod_append, hl₁.2, hl₂.2]

lemma qcg_walk_add {G : Type*} [Monoid G] (h : ℕ → G) (k₁ k₂ : ℕ) :
    walk h (k₁ + k₂) = walk h k₁ * walkSegment h k₁ k₂ := by
  simp only [walk, walkSegment]
  rw [List.ofFn_add, List.prod_append]
  simp

theorem solution (n : ℕ) (S : Set (SUgrp n)) (h : ℕ → SUgrp n) (_hS : ∀ i, h i ∈ S) (k₁ k₂ : ℕ) :
    wordLength S (walk h (k₁ + k₂)) ≤
      wordLength S (walk h k₁) + wordLength S (walkSegment h k₁ k₂) := by
  rw [qcg_walk_add]
  exact qcg_wordLength_mul_le S _ _
