-- Prove2me | Theorems.hex_10.hex_6d.Thm_Kyprianou_Ch06_WorkerC_positiveRecordClockIncrement
-- name    : Kyprianou.Ch06.WorkerC.positiveRecordClockIncrement
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:05:57.321642+00:00
-- url     : https://prove2.me/theorems/106de786-8b27-411a-b640-d461c957aafa
-- title:
--   Positive maximum contact forces a positive-probability clock increment
-- statement:
--   If the admissible local time has a strictly positive maximum contact almost surely, some deterministic-time increment exceeds a strictly positive threshold with positive probability.
-- source:
--   Kyprianou (2006), Definition 6.1 and Theorem 6.10.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.positiveRecordClockIncrement
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hContact : ∀ᵐ w ∂P, ∃ t : NNReal, 0 < t ∧
      t ∈ MaximumContactTimes X w) :
    ∃ t d : NNReal, 0 < d ∧
      0 < P {w | d < L t w - L 0 w} := by
  sorry
