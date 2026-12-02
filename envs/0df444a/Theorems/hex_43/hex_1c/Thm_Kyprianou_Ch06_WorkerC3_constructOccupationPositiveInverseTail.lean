-- Prove2me | Theorems.hex_43.hex_1c.Thm_Kyprianou_Ch06_WorkerC3_constructOccupationPositiveInverseTail
-- name    : Kyprianou.Ch06.WorkerC3.constructOccupationPositiveInverseTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:20:30.07412+00:00
-- url     : https://prove2.me/theorems/431c6293-e028-5a7a-8788-b6441ab6fb79
-- title:
--   Construct the occupation clock and obtain positive occupation after the combined inverse
-- statement:
--   In the negative-irregular case, construct the ordinary maximum-occupation clock as a continuous maximum local time. For the sum of this clock and the given continuous local time, the inverse has a right-envelope stopping-time version and every interval strictly after a finite inverse has positive occupation at maximum contact.
-- source:
--   Combination of the Proved occupation-clock construction and the Proved common-clock positive occupation tail theorem.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_09.hex_56.Thm_Kyprianou_Ch06_WorkerC3_occupationClockIsContinuousMaximumLocalTime
import Theorems.hex_b8.hex_89.Thm_Kyprianou_Ch06_WorkerC3_commonClockInversePositiveOccupationTail
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC3.constructOccupationPositiveInverseTail
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F)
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
        (∀ᵐ w ∂P, ∀ a : NNReal,
          T w < (a : WithTop NNReal) →
          0 < (Measure.map Real.toNNReal
            (volume.restrict (Set.Ici (0 : Real))))
            (MaximumContactTimes X w ∩ Set.Ioo ((T w).untopD 0) a)) := by
  sorry
