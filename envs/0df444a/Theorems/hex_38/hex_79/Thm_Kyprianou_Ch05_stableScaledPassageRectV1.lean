-- Prove2me | Theorems.hex_38.hex_79.Thm_Kyprianou_Ch05_stableScaledPassageRectV1
-- name    : Kyprianou.Ch05.stableScaledPassageRectV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:27:26.236803+00:00
-- url     : https://prove2.me/theorems/38799acb-df95-5f6f-809a-9fd704fa9295
-- title:
--   Stable scaled law on arbitrary measurable rectangles
-- statement:
--   Stable scaled law on arbitrary measurable rectangles
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.stableScaledPassageRectV1 {Omega : Type} [MeasurableSpace Omega]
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
    (x : Real) (hx : 0 < x) (A B : Set Real)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measure.map (fun w : Omega =>
      (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P
      (A ×ˢ B) =
    ∫⁻ u in A ∩ Ioi (0 : Real), ∫⁻ y in B ∩ Ioc (0 : Real) 1,
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (1-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) := by sorry
