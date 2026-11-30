-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.maximumOccupationPositiveCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:57:12.29582+00:00
-- url     : https://prove2.me/submissions/8697bd6f-130a-4640-91f2-c23261bdbb08

import Theorems.hex_7d.hex_a3.Thm_Kyprianou_Ch06_WorkerC_positiveOccupationForcesVariationIrregularity
import Theorems.hex_1b.hex_cf.Thm_Kyprianou_Ch06_WorkerC_variationIrregularityForcesPositiveOccupation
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
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (a : NNReal)
    (hOccupation : (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real))) :
    (0 < a ↔
      ((∀ᵐ omega ∂P, ∀ T : NNReal,
          ∃ C : Real, 0 ≤ C ∧
            ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
              StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n,
                |X (times i.succ) omega -
                  X (times i.castSucc) omega|) ≤ C) ∧
        IsIrregularFor P X 0 (Set.Iio 0))) := by
  exact ⟨Kyprianou.Ch06.WorkerC.positiveOccupationForcesVariationIrregularity
    P F X L hX hClosedRegular hL a hOccupation,
    Kyprianou.Ch06.WorkerC.variationIrregularityForcesPositiveOccupation
      P F X L hX hClosedRegular hL a hOccupation⟩
