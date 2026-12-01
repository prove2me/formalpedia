-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.combinedOccupationClockInverseContact
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:52:08.142893+00:00
-- url     : https://prove2.me/submissions/a76ae7d5-1113-4486-9a2f-d1cf107db18a

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_09.hex_56.Thm_Kyprianou_Ch06_WorkerC3_occupationClockIsContinuousMaximumLocalTime
import Theorems.hex_84.hex_56.Thm_Kyprianou_Ch06_WorkerC3_commonClockInverseStoppedContactVersionWithoutCompleteness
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
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0))
    (r : NNReal) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A ∧
      let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
      let C (t : NNReal) (w : Omega) := L t w + A t w
      ∃ T : Omega → WithTop NNReal,
        IsStopTime G T ∧
        (∀ᵐ w ∂P, T w = inverseLocalTime C r w) ∧
        P {w | T w ≠ ⊤ ∧
          X ((T w).untopD 0) w ≠ runningMaximum X ((T w).untopD 0) w} = 0 := by
  obtain ⟨A, hA⟩ := Kyprianou.Ch06.WorkerC3.occupationClockIsContinuousMaximumLocalTime
    P F X L hX hL hNegativeIrregular
  exact ⟨A, hA, Kyprianou.Ch06.WorkerC3.commonClockInverseStoppedContactVersionWithoutCompleteness
    P F X L A hX hL.1 hL hA r⟩
