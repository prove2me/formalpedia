-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.negativeEntranceRegularityDichotomy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T22:19:03.575382+00:00
-- url     : https://prove2.me/submissions/7ac90f27-30e0-427b-99e1-1988957baef0

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_1a.hex_3d.Thm_Kyprianou_Ch06_WorkerC_positiveEntranceZeroOne
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

/-- Reflection transfers the entrance zero-one law to the negative half-line. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    IsRegularFor P X 0 (Set.Iio 0) ∨ IsIrregularFor P X 0 (Set.Iio 0) := by
  let Y : NNReal → Omega → Real := fun t w => -X t w
  have hY : IsRealLevyProcess P Y :=
    Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hzero := WorkerC.positiveEntranceZeroOne P Y hY
  have htime (w : Omega) :
      firstEntranceTime Y 0 (Set.Ioi 0) w =
        firstEntranceTime X 0 (Set.Iio 0) w := by
    unfold firstEntranceTime
    congr 1
    congr 1
    ext t
    simp [Y, Set.mem_Ioi, Set.mem_Iio]
  have hEvent :
      {w | firstEntranceTime X 0 (Set.Iio 0) w = 0} =
      {w | firstEntranceTime Y 0 (Set.Ioi 0) w = 0} := by
    ext w
    change (firstEntranceTime X 0 (Set.Iio 0) w = 0) ↔
      (firstEntranceTime Y 0 (Set.Ioi 0) w = 0)
    rw [← htime w]
  rcases hzero with hzero | hone
  · right
    change P {w | firstEntranceTime X 0 (Set.Iio 0) w = 0} = 0
    rw [hEvent]
    exact hzero
  · left
    change P {w | firstEntranceTime X 0 (Set.Iio 0) w = 0} = 1
    rw [hEvent]
    exact hone
