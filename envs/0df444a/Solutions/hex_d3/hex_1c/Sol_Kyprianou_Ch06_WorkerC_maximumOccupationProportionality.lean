-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.maximumOccupationProportionality
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:11:06.870275+00:00
-- url     : https://prove2.me/submissions/8c8b3d59-c8bb-4718-90b1-a776df7ba8c8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_74.hex_de.Thm_Kyprianou_Ch06_WorkerC_irregularNegativeOccupationProportionality
import Theorems.hex_52.hex_6a.Thm_Kyprianou_Ch06_WorkerC_negativeRegularOccupationZero
import Theorems.hex_1a.hex_3d.Thm_Kyprianou_Ch06_WorkerC_positiveEntranceZeroOne
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hClosedRegular : IsRegularFor P X 0 (Set.Ici 0))
    (hL : IsContinuousLocalTimeAtMaximum P F X L) :
    ∃ a : NNReal,
      (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) := by
  let Z : NNReal → Omega → Real := fun t w => -X t w
  have hZ := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hEq (w : Omega) : firstEntranceTime Z 0 (Set.Ioi 0) w =
      firstEntranceTime X 0 (Set.Iio 0) w := by
    unfold firstEntranceTime
    congr 2
    ext t
    simp [Z]
  have h01 := Kyprianou.Ch06.WorkerC.positiveEntranceZeroOne P Z hZ
  simp only [hEq] at h01
  rcases h01 with hi | hr
  · exact Kyprianou.Ch06.WorkerC.irregularNegativeOccupationProportionality P F X L hX hClosedRegular hL hi
  · refine ⟨0, ?_⟩
    filter_upwards [Kyprianou.Ch06.WorkerC.negativeRegularOccupationZero P X hX hr] with w hw
    intro t
    simpa using hw t
