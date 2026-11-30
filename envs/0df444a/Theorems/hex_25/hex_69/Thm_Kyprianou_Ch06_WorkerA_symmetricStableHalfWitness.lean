-- Prove2me | Theorems.hex_25.hex_69.Thm_Kyprianou_Ch06_WorkerA_symmetricStableHalfWitness
-- name    : Kyprianou.Ch06.WorkerA.symmetricStableHalfWitness
-- status  : Open
-- author  : @WillR
-- created : 2026-11-28T22:36:07.240051+00:00
-- url     : https://prove2.me/theorems/2569dbfd-cb6a-54d5-b7b2-6ae0dbcafe89
-- title:
--   Symmetric half-stable bounded variation witness
-- statement:
--   Construct the symmetric strictly one-half-stable path law with both open half-lines regular and almost surely bounded variation.
-- source:
--   Kyprianou (2006), Exercise 6.1, pp. 174–175, 329–330.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.symmetricStableHalfWitness :
    ∃ (P : Measure (NNReal → Real)),
      IsProbabilityMeasure P ∧
      Kyprianou.Ch06.IsRealLevyProcess P (fun t omega => omega t) ∧
      (∀ (t : NNReal) (theta : Real),
        (∫ omega : NNReal → Real,
          Complex.exp (Complex.I * (↑(theta * omega t) : Complex)) ∂P) =
          Complex.exp (↑(-(t : Real) * (|theta| ^ (1 / 2 : Real))) : Complex)) ∧
      Kyprianou.Ch06.IsRegularFor P (fun t omega => omega t) 0 (Set.Ioi 0) ∧
      Kyprianou.Ch06.IsRegularFor P (fun t omega => omega t) 0 (Set.Iio 0) ∧
      (∀ᵐ omega ∂P, ∀ T : NNReal,
          ∃ C : Real, 0 ≤ C ∧
            ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
              StrictMono times → times (Fin.last n) ≤ T →
              (∑ i : Fin n,
                |omega (times i.succ) -
                  omega (times i.castSucc)|) ≤ C) := by
  sorry
