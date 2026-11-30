-- Prove2me | Theorems.hex_19.hex_d9.Thm_Kyprianou_Ch05_scaledPassageReflectTestV1
-- name    : Kyprianou.Ch05.scaledPassageReflectTestV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:52:44.819519+00:00
-- url     : https://prove2.me/theorems/19d9823b-c6e4-483f-af22-5421766c70a2
-- title:
--   Change from overshoot and undershoot test coordinates to prelevel and overshoot
-- statement:
--   Change from overshoot and undershoot test coordinates to prelevel and overshoot
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.scaledPassageReflectTestV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal) (hKilled : IsKilledSubordinator P Y death 0)
    (x : Real) (hx : 0 < x) (f : Real × Real → Real) :
    (∫ w in {w : Omega | PassageFinite Y death x w},
      f (Yleft (passageFiniteTime Y death x w) w / x,passageOvershoot Y death x w / x) ∂P) =
    scaledPassageTestExpectation P Y Yleft death x (fun p => f (1-p.2,p.1)) := by sorry
