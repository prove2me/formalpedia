-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.IicUnionIoiV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:00:47.601347+00:00
-- url     : https://prove2.me/submissions/ab236746-6a41-4cb8-867f-f19ce5e756a6

import Mathlib
set_option autoImplicit false
theorem solution (s : NNReal) :
    {a : NNReal | a ≤ s} ∪ {a : NNReal | s < a} = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  show x ≤ s ∨ s < x
  rcases lt_or_ge x s with h | h
  · exact Or.inl (le_of_lt h)
  · rcases eq_or_lt_of_le h with h2 | h2
    · exact Or.inl (h2 ▸ le_rfl)
    · exact Or.inr h2
