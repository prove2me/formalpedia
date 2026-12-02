-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.diffSubsetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:58:26.195575+00:00
-- url     : https://prove2.me/submissions/5dd2e23d-720b-4932-b4c1-65fe672656a3

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : S \ T ⊆ S := by
  exact Set.diff_subset
