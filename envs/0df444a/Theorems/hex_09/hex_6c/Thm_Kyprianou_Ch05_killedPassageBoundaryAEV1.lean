-- Prove2me | Theorems.hex_09.hex_6c.Thm_Kyprianou_Ch05_killedPassageBoundaryAEV1
-- name    : Kyprianou.Ch05.killedPassageBoundaryAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:57:44.708949+00:00
-- url     : https://prove2.me/theorems/096c177f-ca91-5bf8-8681-fe29941f75ae
-- title:
--   killedPassageBoundaryAEV1
-- statement:
--   The finite killed clock equals the finite un-killed clock before death. Right continuity and the left-limit version give nonnegative overshoot and an undershoot in the feasible interval.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.killedPassageBoundaryAEV1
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
    (x : ℝ) (hx : 0 < x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w →
      0 ≤ passageOvershoot Y death x w ∧ passageUndershoot Y Yleft death x w ∈ Icc 0 x := by sorry
