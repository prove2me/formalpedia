-- Prove2me | Theorems.hex_16.hex_42.Thm_Kyprianou_Ch06_WorkerC_contactOccupationTonelli
-- name    : Kyprianou.Ch06.WorkerC.contactOccupationTonelli
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:17:45.876241+00:00
-- url     : https://prove2.me/theorems/164262ec-bad1-5746-a1e2-b46aefbdbfc0
-- title:
--   Tonelli positivity equivalence for finite contact occupation
-- statement:
--   Positive probability of positive contact occupation on a finite horizon is equivalent to positivity of the time integral of contact probabilities.
-- source:
--   Kyprianou (2006), Theorem 6.8, p. 146

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.contactOccupationTonelli
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (C : Set (NNReal × Omega)) (hC : MeasurableSet C)
    (T : NNReal) :
    let V := Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))
    let U := V.restrict (Set.Icc 0 T)
    0 < P {w | 0 < (∫ s, if (s,w) ∈ C then (1 : Real) else 0 ∂U)} ↔
      0 < (∫⁻ s, P {w | (s,w) ∈ C} ∂U) := by
  sorry
