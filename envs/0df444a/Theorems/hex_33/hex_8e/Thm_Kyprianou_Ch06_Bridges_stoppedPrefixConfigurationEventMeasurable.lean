-- Prove2me | Theorems.hex_33.hex_8e.Thm_Kyprianou_Ch06_Bridges_stoppedPrefixConfigurationEventMeasurable
-- name    : Kyprianou.Ch06.Bridges.stoppedPrefixConfigurationEventMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T23:05:55.157885+00:00
-- url     : https://prove2.me/theorems/338e28f9-9a03-5b8b-b150-07cc5c80b253
-- title:
--   Kyprianou.Ch06.Bridges.stoppedPrefixConfigurationEventMeasurable
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch06.Bridges.stoppedPrefixConfigurationEventMeasurable from oversized parent candidate 9fd80f52c9afea02af9cb97dd1771d09903b346d41d65f52b09588ba6e793a3e.
-- source:
--   candidate-decomposition:e9ddef36-ce25-5bd2-8d49-38ee0056a21d:9fd80f52c9afea02af9cb97dd1771d09903b346d41d65f52b09588ba6e793a3e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

namespace Kyprianou.Ch06.Bridges
theorem stoppedPrefixConfigurationEventMeasurable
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
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (s : NNReal)
    (hStop : IsStopTime F (fun w => excursionInverseClockV2 L s w))
    (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (hA : MeasurableSet A)
    (hPartition : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
      Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
        {a : NNReal × ExcursionMarkV2 | s < a.1} ∧
      ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ))
    (t : NNReal) :
    MeasurableSet[F t]
      ({w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} ∩
       {w | excursionInverseClockV2 L s w ≤ (t : WithTop NNReal)}) := by sorry
end Kyprianou.Ch06.Bridges
