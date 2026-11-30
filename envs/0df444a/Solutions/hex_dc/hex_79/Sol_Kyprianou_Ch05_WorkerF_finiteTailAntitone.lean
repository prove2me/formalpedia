-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.finiteTailAntitone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:18:08.92371+00:00
-- url     : https://prove2.me/submissions/decce420-b26f-4d3d-a8f5-744006f13d0b

import Mathlib
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false


/-- Monotonicity of the strict tail follows from inclusion and finiteness. -/
theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Antitone (fun x : ℝ => (μ (Ioi x)).toReal) := by
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Ioi_subset_Ioi hab))

