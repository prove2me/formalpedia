-- Prove2me | Theorems.hex_45.hex_34.Thm_Kyprianou_Ch06_WorkerC_irregularNegativeOccupationClockLocalTime
-- name    : Kyprianou.Ch06.WorkerC.irregularNegativeOccupationClockLocalTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:57:51.461887+00:00
-- url     : https://prove2.me/theorems/4534ad01-db82-53cc-bde5-30268cf93eb0
-- title:
--   Occupation time as an irregular maximum local time
-- statement:
--   For a real Levy process whose zero is irregular for the open negative half-line, there is an adapted occupation clock A. Its paths start at zero, are nondecreasing and one-Lipschitz; its Stieltjes measure is supported on maximum-contact times; it is nontrivial and inherits raw-filtration regeneration from the given local time. At every finite horizon, A equals the Lebesgue occupation integral of the running maximum contact set.
-- source:
--   Source-faithful auxiliary obligation for the exact open parent Kyprianou.Ch06.WorkerC.irregularNegativeOccupationProportionality (74de01b7-67df-5565-b6a6-47d7cc215ce5), derived from its adapted occupation-clock construction and Proved support/regeneration dependencies.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

namespace Kyprianou.Ch06.WorkerC

/-- Under negative-side irregularity, ordinary occupation at the running maximum is itself a continuous local time with its occupation identity. -/
theorem irregularNegativeOccupationClockLocalTime
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0)) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A ∧
      (∀ᵐ w ∂P, ∀ t : NNReal,
        (A t w : Real) =
          ∫ s in Set.Icc (0 : NNReal) t,
            if X s w = runningMaximum X s w then (1 : Real) else 0
              ∂(Measure.map Real.toNNReal
                (volume.restrict (Set.Ici (0 : Real))))) := by
  sorry

end Kyprianou.Ch06.WorkerC
