-- Prove2me | Theorems.hex_14.hex_3e.Thm_Kyprianou_Ch05_finitePassageGeometricBoundV1
-- name    : Kyprianou.Ch05.finitePassageGeometricBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:35:16.638598+00:00
-- url     : https://prove2.me/theorems/143eefd6-be34-45c8-9a81-5842f1d0e175
-- title:
--   Non-passage probability bounded by Laplace transform
-- statement:
--   Non-passage probability bounded by Laplace transform
-- source:
--   Kyprianou (2006), Theorem 5.7; finite-mean passage and creeping reduction.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.finitePassageGeometricBoundV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (x : Real) (n : Nat) (hn : 0 < n) :
    P {w | ¬ PassageFinite Y death x w} * ENNReal.ofReal (Real.exp (-x)) ≤
      (∫⁻ w, ENNReal.ofReal (Real.exp (-Y (n : NNReal) w)) ∂P) := by sorry
