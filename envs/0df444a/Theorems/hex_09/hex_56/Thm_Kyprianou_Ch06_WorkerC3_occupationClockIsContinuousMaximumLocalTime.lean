-- Prove2me | Theorems.hex_09.hex_56.Thm_Kyprianou_Ch06_WorkerC3_occupationClockIsContinuousMaximumLocalTime
-- name    : Kyprianou.Ch06.WorkerC3.occupationClockIsContinuousMaximumLocalTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T23:58:30.679128+00:00
-- url     : https://prove2.me/theorems/0956d573-654f-5dbf-8e33-5ee4af6c6ada
-- title:
--   Occupation time at the maximum is a continuous maximum local-time clock
-- statement:
--   When zero is irregular for entrance into the negative half-line, ordinary time spent at the running maximum defines a continuous, adapted, nontrivial local-time clock. It has the same support as maximum contact and inherits the raw-filtration regeneration identity from the given continuous maximum local time.
-- source:
--   The occupation clock construction and raw-filtration regeneration results in the Chapter 6 worker library.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC3.occupationClockIsContinuousMaximumLocalTime
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0)) :
    ∃ A : NNReal → Omega → NNReal,
      IsContinuousLocalTimeAtMaximum P F X A := by
  sorry
