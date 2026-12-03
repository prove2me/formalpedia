-- Prove2me | Theorems.hex_08.hex_93.Thm_stoppedPrefixFrozenConfigurationEventMeasurable
-- name    : stoppedPrefixFrozenConfigurationEventMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T00:13:30.860802+00:00
-- url     : https://prove2.me/theorems/08935c8d-cd21-5dbd-9e01-95b2c4c44248
-- title:
--   stoppedPrefixFrozenConfigurationEventMeasurable
-- statement:
--   Automatically extracted helper theorem stoppedPrefixFrozenConfigurationEventMeasurable from oversized parent candidate 71c4fc0adba1d696dc1c7d086da92cd8c742e7ab1c439db3e73334c4813a87b0.
-- source:
--   candidate-decomposition:338e28f9-9a03-5b8b-b150-07cc5c80b253:71c4fc0adba1d696dc1c7d086da92cd8c742e7ab1c439db3e73334c4813a87b0

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem stoppedPrefixFrozenConfigurationEventMeasurable
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (s t : NNReal)
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A) :
    MeasurableSet[F t]
      {w | (preterminalExcursionConfigurationV2
        (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} := by sorry
