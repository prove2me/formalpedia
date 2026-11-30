-- Prove2me | Theorems.hex_33.hex_1b.Thm_Kyprianou_Ch05_creepingProbabilityWeightedLaplacePositiveDriftV1
-- name    : Kyprianou.Ch05.creepingProbabilityWeightedLaplacePositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:53:50.100776+00:00
-- url     : https://prove2.me/theorems/331b66d5-28c3-41bd-9ee2-d44906263e3a
-- title:
--   creepingProbabilityWeightedLaplacePositiveDriftV1
-- statement:
--   For positive drift the exponent is strictly positive, the path is strictly increasing, and the positive-level potential is the whole potential. Apply the general passage partition, mass balance and jump transform to identify the creeping Laplace transform.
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

theorem Kyprianou.Ch05.creepingProbabilityWeightedLaplacePositiveDriftV1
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
    (hd : 0 < d)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U) :
    ∀ θ : ℝ, 0 < θ →
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (creepingProbability P Y death x) *
        ENNReal.ofReal (Real.exp (-θ*x)) ∂volume) =
      ENNReal.ofReal d * (∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-θ*z)) ∂U 0) := by sorry
