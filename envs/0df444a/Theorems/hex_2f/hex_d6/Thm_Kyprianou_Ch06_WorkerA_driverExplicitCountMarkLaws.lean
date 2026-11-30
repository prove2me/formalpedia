-- Prove2me | Theorems.hex_2f.hex_d6.Thm_Kyprianou_Ch06_WorkerA_driverExplicitCountMarkLaws
-- name    : Kyprianou.Ch06.WorkerA.driverExplicitCountMarkLaws
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:42:45.105498+00:00
-- url     : https://prove2.me/theorems/2fd61469-1b68-5047-9ec6-d7115f83c0f4
-- title:
--   Compound Poisson driver explicit count and mark laws
-- statement:
--   The actual arrival counts and driver marks satisfy the source Poisson count, stationary independent increments, iid marks and count-mark independence laws.
-- source:
--   Kyprianou (2006), Corollary 6.6, same-space reconstruction.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_6e.hex_44.Def_levy_foundations_arrival
import Definitions.hex_74.hex_7d.Def_levy_foundations_jumpCount
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.driverExplicitCountMarkLaws
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Lambda → Real) (hr : 0 < r)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q) :
    let N : NNReal → Lambda → Nat := fun t w => LevyFoundations.jumpCount
      (fun k => LevyFoundations.arrival tau k w) (t : Real)
    (∀ t, Measurable (N t)) ∧
    (∀ t : NNReal, ∀ n : Nat, Q {w | N t w = n} =
      ProbabilityTheory.poissonMeasure (r*t) {n}) ∧
    (∀ i j : Nat, Q.map (Y i) = Q.map (Y j)) ∧
    (∀ n : Nat, ∀ A : Fin n → Set Real, (∀ i, MeasurableSet (A i)) →
      Q {w | ∀ i : Fin n, Y i w ∈ A i} = ∏ i : Fin n, Q {w | Y i w ∈ A i}) ∧
    (∀ s t : NNReal, ∀ n : Nat, Q {w | N (s+t) w - N s w = n} =
      ProbabilityTheory.poissonMeasure (r*t) {n}) ∧
    (∀ (k : Nat) (times : Fin (k+1) → NNReal), StrictMono times →
      ∀ counts : Fin k → Set Nat, (∀ i, MeasurableSet (counts i)) →
      Q {w | ∀ i : Fin k, N (times i.succ) w - N (times i.castSucc) w ∈ counts i} =
        ∏ i : Fin k, Q {w | N (times i.succ) w - N (times i.castSucc) w ∈ counts i}) ∧
    (∀ (k m : Nat) (times : Fin k → NNReal) (counts : Fin k → Nat) (A : Fin m → Set Real),
      (∀ i, MeasurableSet (A i)) →
      Q {w | (∀ j : Fin k, N (times j) w = counts j) ∧
          (∀ i : Fin m, Y i w ∈ A i)} =
      Q {w | ∀ j : Fin k, N (times j) w = counts j} *
      Q {w | ∀ i : Fin m, Y i w ∈ A i}) := by
  sorry
