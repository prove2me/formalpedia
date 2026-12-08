-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.memUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:45:49.434388+00:00
-- url     : https://prove2.me/submissions/830c17bd-faea-45a8-8d93-4dff4c678c7f

import Mathlib.MeasureTheory.MeasurableSpace.Defs
set_option autoImplicit false
theorem solution (α : Type) [MeasurableSpace α] (a : α) : a ∈ (Set.univ : Set α) := by 
  first | rfl | trivial | tauto
