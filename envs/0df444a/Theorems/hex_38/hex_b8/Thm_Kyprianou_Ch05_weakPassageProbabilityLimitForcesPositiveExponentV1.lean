-- Prove2me | Theorems.hex_38.hex_b8.Thm_Kyprianou_Ch05_weakPassageProbabilityLimitForcesPositiveExponentV1
-- name    : Kyprianou.Ch05.weakPassageProbabilityLimitForcesPositiveExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:03:09.10401+00:00
-- url     : https://prove2.me/theorems/38b8292c-3623-4d70-9fba-8a9ac2016b61
-- title:
--   A probability weak limit of the normalised passage pair forces a positive Laplace exponent
-- statement:
--   A probability weak limit of the normalised passage pair forces a positive Laplace exponent
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.weakPassageProbabilityLimitForcesPositiveExponentV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (l : Filter Real) [NeBot l] (hp : ∀ᶠ x in l, 0 < x)
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w in {w : Omega | PassageFinite Y death x w},
        f (Yleft (passageFiniteTime Y death x w) w / x,
          passageOvershoot Y death x w / x) ∂P) l (nhds (∫ z, f z ∂mu))) :
    0 < Phi 1 := by sorry
