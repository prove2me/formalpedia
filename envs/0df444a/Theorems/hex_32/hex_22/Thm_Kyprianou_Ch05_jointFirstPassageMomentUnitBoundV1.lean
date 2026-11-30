-- Prove2me | Theorems.hex_32.hex_22.Thm_Kyprianou_Ch05_jointFirstPassageMomentUnitBoundV1
-- name    : Kyprianou.Ch05.jointFirstPassageMomentUnitBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:08:17.99225+00:00
-- url     : https://prove2.me/theorems/3222d93a-9c75-4c2a-a93e-79ae69f2a4a7
-- title:
--   Nonnegative exponential marks of a finite crossing have expectation between zero and one
-- statement:
--   Nonnegative exponential marks of a finite crossing have expectation between zero and one
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.jointFirstPassageMomentUnitBoundV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x beta gamma : Real) (hx : 0 < x) (hb : 0 ≤ beta) (hg : 0 ≤ gamma) (jumpOnly : Bool) :
    0 ≤ jointFirstPassageMoment P Y Yleft death beta gamma x jumpOnly ∧
      jointFirstPassageMoment P Y Yleft death beta gamma x jumpOnly ≤ 1 := by sorry
