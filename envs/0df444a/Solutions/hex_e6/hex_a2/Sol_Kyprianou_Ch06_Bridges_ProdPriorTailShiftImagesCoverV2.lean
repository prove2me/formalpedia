-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorTailShiftImagesCoverV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:39:59.883452+00:00
-- url     : https://prove2.me/submissions/41ef4710-e2c1-41ed-a224-ebe75d2f7c1c

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | a.1 ≤ s} ∪
      Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} = Set.univ := by
  ext b
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases eq_or_lt_of_le (bot_le : (0 : NNReal) ≤ b.1) with h0 | hpos
  · have hb0 : b.1 = 0 := h0.symm
    refine Or.inl ?_
    refine ⟨(s, b.2), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      exact le_rfl
    · simp only
      have hs : s - s = (0 : NNReal) := by simp
      simp only [hs]
      apply Prod.ext
      · simp [hb0]
      · rfl
  · refine Or.inr ?_
    refine ⟨(s + b.1, b.2), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      have hlt : s < s + b.1 := by
        have h0lt : (0 : NNReal) < b.1 := hpos
        calc s = s + 0 := by simp
          _ < s + b.1 := by gcongr
      exact hlt
    · simp only
      have hsub : s + b.1 - s = b.1 := add_tsub_cancel_left s b.1
      simp only [hsub]
