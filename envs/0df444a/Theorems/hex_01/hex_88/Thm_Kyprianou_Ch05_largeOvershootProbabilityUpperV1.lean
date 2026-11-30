-- Prove2me | Theorems.hex_01.hex_88.Thm_Kyprianou_Ch05_largeOvershootProbabilityUpperV1
-- name    : Kyprianou.Ch05.largeOvershootProbabilityUpperV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:59:51.524741+00:00
-- url     : https://prove2.me/theorems/01882ef8-a092-4b99-be24-44c5dd5b2a40
-- title:
--   Finite positive overshoot probability is bounded by the potential-tail product
-- statement:
--   Finite positive overshoot probability is bounded by the potential-tail product
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.largeOvershootProbabilityUpperV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x r : Real) (hx : 0 < x) (hr : 0 < r)
    (hU : (U 0) (Icc 0 x) < ⊤) (hPi : Pi (Ioi r) < ⊤) :
    (P {w | PassageFinite Y death x w ∧ r < passageOvershoot Y death x w}).toReal ≤
      ((U 0) (Icc 0 x)).toReal*(Pi (Ioi r)).toReal := by sorry
