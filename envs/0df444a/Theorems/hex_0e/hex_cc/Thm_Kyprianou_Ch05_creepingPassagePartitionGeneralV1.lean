-- Prove2me | Theorems.hex_0e.hex_cc.Thm_Kyprianou_Ch05_creepingPassagePartitionGeneralV1
-- name    : Kyprianou.Ch05.creepingPassagePartitionGeneralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:46:09.628178+00:00
-- url     : https://prove2.me/theorems/0ecc6cc9-7b96-51ff-910e-ad4efeb73201
-- title:
--   creepingPassagePartitionGeneralV1
-- statement:
--   The finite-passage partition by zero and positive overshoot uses the boundary and joint kernel results, both of which hold for arbitrary killed subordinators. No infinite-activity assumption is required.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.creepingPassagePartitionGeneralV1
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
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (x : ℝ) (hx : 0 < x) :
    ENNReal.ofReal (creepingProbability P Y death x) +
      jumpPotentialKernel (U 0) Pi x (Ioi 0) (Icc 0 x) =
        P {w | PassageFinite Y death x w} := by sorry
