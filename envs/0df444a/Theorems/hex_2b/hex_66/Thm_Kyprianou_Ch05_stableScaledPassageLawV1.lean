-- Prove2me | Theorems.hex_2b.hex_66.Thm_Kyprianou_Ch05_stableScaledPassageLawV1
-- name    : Kyprianou.Ch05.stableScaledPassageLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:10:07.342851+00:00
-- url     : https://prove2.me/theorems/2b665756-4f27-5688-a968-04837bc45b19
-- title:
--   Stable subordinator scaled passage pair has level independent law
-- statement:
--   Stable subordinator scaled passage pair has level independent law
-- source:
--   Kyprianou (2006), Exercise 5.6(iii), pp. 135–136, 325–326

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stableScaledPassageLawV1
    {Omega : Type} [MeasurableSpace Omega]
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
    (hLeft : IsLeftLimitVersion P Y Yleft) :
  ∀ x y : Real, 0 < x → 0 < y → Measure.map (fun w : Omega => (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P = Measure.map (fun w : Omega => (passageOvershoot Y death y w / y, passageUndershoot Y Yleft death y w / y)) P := by sorry
