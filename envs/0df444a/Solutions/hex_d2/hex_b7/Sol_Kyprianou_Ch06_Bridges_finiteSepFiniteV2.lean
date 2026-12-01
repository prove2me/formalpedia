-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteSepFiniteV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:45:48.760163+00:00
-- url     : https://prove2.me/submissions/a30a5760-1161-4e9e-b471-caf9e178e0b7

import Mathlib
set_option autoImplicit false

theorem solution {α : Type} (s : Set α) (p : α → Prop) (h : s.Finite) : {x ∈ s | p x}.Finite := by
  exact h.subset (Set.sep_subset _ _)
