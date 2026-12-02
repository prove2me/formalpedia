-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.diracUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:30:06.153096+00:00
-- url     : https://prove2.me/submissions/b33901ec-c987-429f-bd7d-cf66651fd99e

import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory
set_option autoImplicit false
theorem solution (α : Type) [MeasurableSpace α] (a : α) :
    Measure.dirac a Set.univ = 1 := by
  simp
