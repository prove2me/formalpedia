-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.interUnionDistribV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:38:06.661194+00:00
-- url     : https://prove2.me/submissions/ad58e961-0a46-4c7b-b36b-3c8d7e102c40

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (s t u : Set α) :
    s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) := by
  ext x
  simp only [Set.mem_inter, Set.mem_union]
  constructor
  · intro h
    cases h.2 with
    | inl ht => exact Or.inl ⟨h.1, ht⟩
    | inr hu => exact Or.inr ⟨h.1, hu⟩
  · intro h
    cases h with
    | inl ht => exact ⟨ht.1, Or.inl ht.2⟩
    | inr hu => exact ⟨hu.1, Or.inr hu.2⟩
