-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.emptyDiffV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:53:00.140668+00:00
-- url     : https://prove2.me/submissions/dc3a3693-f142-4e5b-be6e-7d8fb68ca8df

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : (∅ : Set α) \ S = (∅ : Set α) := by
  simp
