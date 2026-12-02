-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.subsetInterRightV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:46:38.135119+00:00
-- url     : https://prove2.me/submissions/f8719971-cc87-4ad6-ba06-8a1b476f485f

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : S ∩ T ⊆ T := by
  exact Set.inter_subset_right
