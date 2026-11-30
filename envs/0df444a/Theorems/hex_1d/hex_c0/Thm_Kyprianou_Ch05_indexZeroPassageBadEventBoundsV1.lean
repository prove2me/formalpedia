-- Prove2me | Theorems.hex_1d.hex_c0.Thm_Kyprianou_Ch05_indexZeroPassageBadEventBoundsV1
-- name    : Kyprianou.Ch05.indexZeroPassageBadEventBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:46:23.747869+00:00
-- url     : https://prove2.me/theorems/1dc0f87d-2d5c-5e84-bb5b-9d65f6c53404
-- title:
--   Bound the small-index adverse events by one minus the potential-tail product
-- statement:
--   Bound the small-index adverse events by one minus the potential-tail product
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.indexZeroPassageBadEventBoundsV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (x a m : Real) (hx : 0 < x) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hm : 0 < m) :
    (P {w | PassageFinite Y death x w ∧
      Yleft (passageFiniteTime Y death x w) w / x > a}).toReal ≤
        1-((U 0) (Icc 0 (a*x))).toReal * (Pi (Ioi ((1+m)*x))).toReal ∧
    (P {w | PassageFinite Y death x w ∧
      passageOvershoot Y death x w / x ≤ m}).toReal ≤
        1-((U 0) (Icc 0 (a*x))).toReal * (Pi (Ioi ((1+m)*x))).toReal := by sorry
