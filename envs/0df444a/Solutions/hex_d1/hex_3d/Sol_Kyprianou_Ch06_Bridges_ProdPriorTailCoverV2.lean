-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdPriorTailCoverV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:34:36.28839+00:00
-- url     : https://prove2.me/submissions/d115ef03-9a7f-4a11-b7c5-19200cdcdf9b

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) :
    ({a : NNReal × E | a.1 ≤ s} : Set (NNReal × E)) ∪ ({a : NNReal × E | s < a.1} : Set (NNReal × E)) = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  show x.1 ≤ s ∨ s < x.1
  rcases lt_or_ge x.1 s with h | h
  · exact Or.inl (le_of_lt h)
  · rcases eq_or_lt_of_le h with h2 | h2
    · exact Or.inl (h2 ▸ le_rfl)
    · exact Or.inr h2
