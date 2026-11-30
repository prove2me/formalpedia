-- Prove2me | Theorems.hex_45.hex_74.Thm_Kyprianou_Ch05_indexOneBadEventUpperV1
-- name    : Kyprianou.Ch05.indexOneBadEventUpperV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:59:04.496061+00:00
-- url     : https://prove2.me/theorems/4574248a-23f0-58cf-a3e1-ac0af0d132fb
-- title:
--   Index-one bad crossing events are bounded by overshoot events at two barriers
-- statement:
--   Index-one bad crossing events are bounded by overshoot events at two barriers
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

theorem Kyprianou.Ch05.indexOneBadEventUpperV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x e δ : Real) (hx : 0 < x) (he : 0 < e) (hd : 0 < δ) (hd1 : δ < 1) (hde : δ < e)
    (hU : ∀ b : Real, 0 < b → (U 0) (Icc 0 b) < ⊤)
    (hPi : ∀ r : Real, 0 < r → Pi (Ioi r) < ⊤) :
    (P {w : Omega | PassageFinite Y death x w ∧
      (|Yleft (passageFiniteTime Y death x w) w / x - 1| > e ∨
        passageOvershoot Y death x w / x > e)}).toReal ≤
      ((U 0) (Icc 0 x)).toReal*(Pi (Ioi (e*x))).toReal +
      ((U 0) (Icc 0 ((1-δ)*x))).toReal*(Pi (Ioi ((δ/2)*x))).toReal := by sorry
