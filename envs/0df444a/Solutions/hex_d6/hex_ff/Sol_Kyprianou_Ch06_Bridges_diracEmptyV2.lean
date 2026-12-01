-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.diracEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:29:14.273368+00:00
-- url     : https://prove2.me/submissions/ab35d491-8bab-4e56-9379-673ba8474629

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (a : α) : (Measure.dirac a) ∅ = 0 := by
  simp
