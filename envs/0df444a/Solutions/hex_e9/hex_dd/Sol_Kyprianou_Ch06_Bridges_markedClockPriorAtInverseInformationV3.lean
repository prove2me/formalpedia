-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markedClockPriorAtInverseInformationV3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T23:16:46.86365+00:00
-- url     : https://prove2.me/submissions/af2d5c19-1b12-497f-915c-2cde7d052f0d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Theorems.hex_33.hex_8e.Thm_Kyprianou_Ch06_Bridges_stoppedPrefixConfigurationEventMeasurable
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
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
        {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ)) :
    MeasurableSet[InformationAtStop F (fun w => excursionInverseClockV2 L s w)]
      {w | (preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} := by
  classical
  apply (Kyprianou.Ch06.WorkerC.stoppedInformationCharacterisation
    F (fun w => excursionInverseClockV2 L s w) hStop
    {w | (preterminalExcursionConfigurationV2 X L w).restrict
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A}).2
  intro t
  simpa [Set.inter_comm] using
    (Kyprianou.Ch06.Bridges.stoppedPrefixConfigurationEventMeasurable
      P X F L hX hLocal hComplete hAdapted hIndependentOfPast hMarked s hStop
      A hA hPartition t)
