-- Prove2me | Theorems.hex_0e.hex_52.Thm_Kyprianou_Ch05_creepingRationalPassageCoverV1
-- name    : Kyprianou.Ch05.creepingRationalPassageCoverV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:33.929544+00:00
-- url     : https://prove2.me/theorems/0e52537d-4078-4f3c-9e2c-4a18e8e2b963
-- title:
--   creepingRationalPassageCoverV1
-- statement:
--   On the common monotone left-limit event use the finite strict clock at x and the rational separator. The marked-clock uniqueness theorem identifies passage of the rational barrier at the same time.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingRationalPassageCoverV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : ℝ) (hx : 0 < x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w → passageOvershoot Y death x w = 0 →
      0 < passageUndershoot Y Yleft death x w →
      ∃ r : ℚ, 0 < (r : ℝ) ∧ (r : ℝ) < x ∧
        PassageFinite Y death r w ∧ 0 < passageOvershoot Y death r w ∧
        passageOvershoot Y death r w ∈ ({x - (r : ℝ)} : Set ℝ) ∧
        passageUndershoot Y Yleft death r w ∈ Icc 0 (r : ℝ) := by sorry
