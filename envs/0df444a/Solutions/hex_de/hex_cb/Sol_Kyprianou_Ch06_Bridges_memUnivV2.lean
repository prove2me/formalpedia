-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.memUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:36:08.698274+00:00
-- url     : https://prove2.me/submissions/0be19829-643f-4339-9e4e-3dd2ef4e9f69

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) [MeasurableSpace α] (a : α) : a ∈ (Set.univ : Set α) := by
  simp
