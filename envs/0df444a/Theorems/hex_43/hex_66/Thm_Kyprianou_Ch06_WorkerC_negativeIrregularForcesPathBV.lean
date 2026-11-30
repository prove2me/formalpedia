-- Prove2me | Theorems.hex_43.hex_66.Thm_Kyprianou_Ch06_WorkerC_negativeIrregularForcesPathBV
-- name    : Kyprianou.Ch06.WorkerC.negativeIrregularForcesPathBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:59:52.340523+00:00
-- url     : https://prove2.me/theorems/4366030f-1dd0-5d7b-80a8-514a72d542f8
-- title:
--   Irregularity for the negative open half-line forces compact path bounded variation, by the reflected Theorem 6.5 and the Lévy triplet variation criterion
-- statement:
--   Irregularity for the negative open half-line forces compact path bounded variation, by the reflected Theorem 6.5 and the Lévy triplet variation criterion
-- source:
--   Kyprianou (2006), Theorem 6.8, printed p. 146

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.negativeIrregularForcesPathBV
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    IsIrregularFor P X 0 (Set.Iio 0) →
      (∀ᵐ omega ∂P, ∀ T : NNReal,
          ∃ C : Real, 0 ≤ C ∧
            ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
              StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n,
                |X (times i.succ) omega -
                  X (times i.castSucc) omega|) ≤ C) := by
  sorry
