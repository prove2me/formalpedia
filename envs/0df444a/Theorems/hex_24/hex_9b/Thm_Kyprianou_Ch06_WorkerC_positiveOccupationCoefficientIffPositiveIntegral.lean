-- Prove2me | Theorems.hex_24.hex_9b.Thm_Kyprianou_Ch06_WorkerC_positiveOccupationCoefficientIffPositiveIntegral
-- name    : Kyprianou.Ch06.WorkerC.positiveOccupationCoefficientIffPositiveIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:59:54.920394+00:00
-- url     : https://prove2.me/theorems/249bb81d-6f9d-5072-a0fb-d2e55f0abbbe
-- title:
--   The occupation coefficient is positive iff positive contact occupation occurs with positive probability
-- statement:
--   The occupation coefficient is positive iff positive contact occupation occurs with positive probability
-- source:
--   Kyprianou (2006), Theorem 6.8, printed p. 146

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.positiveOccupationCoefficientIffPositiveIntegral
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hClosedRegular : IsRegularFor P X 0 (Set.Ici 0))
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (a : NNReal)
    (hOccupation : (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real))) :
    0 < a ↔
      (∃ t : NNReal, 0 < P {w | 0 < (∫ s in Set.Icc (0 : NNReal) t,
        if X s w = runningMaximum X s w
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))}) := by
  sorry
