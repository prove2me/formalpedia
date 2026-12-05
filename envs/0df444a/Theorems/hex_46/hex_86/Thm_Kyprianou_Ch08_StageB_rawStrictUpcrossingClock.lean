-- Prove2me | Theorems.hex_46.hex_86.Thm_Kyprianou_Ch08_StageB_rawStrictUpcrossingClock
-- name    : Kyprianou.Ch08.StageB.rawStrictUpcrossingClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:17:30.620514+00:00
-- url     : https://prove2.me/theorems/4686bcd9-be1f-5ee7-a362-9b152965a07e
-- title:
--   Measurable strict upcrossing clock on raw path space
-- statement:
--   There is a jointly measurable level and raw path clock giving the exact positive-time strict upcrossing time of every right-continuous path.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- On raw path space, the strict upcrossing clock is measurable after
    using just a fixed countable dense set. For right-continuous paths
    it is the exact infimum of all positive strict crossing times. -/

theorem Kyprianou.Ch08.StageB.rawStrictUpcrossingClock :
    ∃ T : ℝ × (ℝ≥0 → ℝ) → WithTop ℝ≥0, Measurable T ∧
      ∀ (a : ℝ) (f : ℝ≥0 → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        T (a,f) = sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0,
          0 < t ∧ (t : WithTop ℝ≥0) = u ∧ a < f t} := by sorry
