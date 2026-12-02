-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.unionSubsetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:02:22.102151+00:00
-- url     : https://prove2.me/submissions/36516a7d-a477-4de4-beab-051aa8f561d9

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T U : Set α) (h1 : S ⊆ U) (h2 : T ⊆ U) : S ∪ T ⊆ U := by
  exact Set.union_subset h1 h2
