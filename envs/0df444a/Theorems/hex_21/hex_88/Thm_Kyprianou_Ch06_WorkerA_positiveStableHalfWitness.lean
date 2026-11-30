-- Prove2me | Theorems.hex_21.hex_88.Thm_Kyprianou_Ch06_WorkerA_positiveStableHalfWitness
-- name    : Kyprianou.Ch06.WorkerA.positiveStableHalfWitness
-- status  : Open
-- author  : @WillR
-- created : 2026-11-28T22:36:07.324134+00:00
-- url     : https://prove2.me/theorems/2188a67a-95ad-5868-a5da-4763220358f0
-- title:
--   Positive half-stable bounded variation witness
-- statement:
--   Construct the positive one-half-stable subordinator path law with the positive half-line regular and the negative half-line irregular, and almost surely bounded variation.
-- source:
--   Kyprianou (2006), Exercise 6.1, pp. 174–175, 329–330.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.positiveStableHalfWitness :
    ∃ (P : Measure (NNReal → Real)),
      IsProbabilityMeasure P ∧
      Kyprianou.Ch06.IsRealLevyProcess P (fun t omega => omega t) ∧
      (∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
        (∫ omega : NNReal → Real,
          Real.exp (-(lambda * omega t)) ∂P) =
          Real.exp (-(t : Real) * (lambda ^ (1 / 2 : Real)))) ∧
      Kyprianou.Ch06.IsRegularFor P (fun t omega => omega t) 0 (Set.Ioi 0) ∧
      Kyprianou.Ch06.IsIrregularFor P (fun t omega => omega t) 0 (Set.Iio 0) ∧
      (∀ᵐ omega ∂P, ∀ t : NNReal, 0 ≤ omega t) ∧
      (∀ᵐ omega ∂P, ∀ T : NNReal,
          ∃ C : Real, 0 ≤ C ∧
            ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
              StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n,
                |omega (times i.succ) -
                  omega (times i.castSucc)|) ≤ C) := by
  sorry
