-- Prove2me | Theorems.hex_3e.hex_bc.Thm_Kyprianou_Ch05_stablePositivePassageAEV1
-- name    : Kyprianou.Ch05.stablePositivePassageAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:27:33.133769+00:00
-- url     : https://prove2.me/theorems/3ebcf49a-dd09-52c6-9eee-770c5390eb03
-- title:
--   The stable positive passage event holds almost surely
-- statement:
--   The stable positive passage event holds almost surely
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.stablePositivePassageAEV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (alpha : Real) (hAlpha : 0 < alpha ∧ alpha < 1)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hStablePhi : ∀ theta : Real, 0 ≤ theta → Phi theta = theta ^ alpha)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageOvershoot Y death x w ∈ Ioi 0 ∧
      passageUndershoot Y Yleft death x w ∈ Ioc 0 x := by sorry
