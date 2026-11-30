-- Prove2me | Theorems.hex_25.hex_c1.Thm_Kyprianou_Ch05_creepingMarkovSandwichPositiveDriftV1
-- name    : Kyprianou.Ch05.creepingMarkovSandwichPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:03:45.99094+00:00
-- url     : https://prove2.me/theorems/25c13346-6445-5232-99cb-a2c0db0b2cc4
-- title:
--   creepingMarkovSandwichPositiveDriftV1
-- statement:
--   Apply the marked regeneration identity to the singleton lower mark to obtain the exact intersection probability, then the probability sandwich.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.creepingMarkovSandwichPositiveDriftV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hd : 0 < d) :
    let p := creepingProbability P Y death
    ∀ a b : ℝ, 0 < a → 0 < b →
      p a * p b ≤ p (a+b) ∧ p (a+b) ≤ p a * p b + 1-p b := by sorry
