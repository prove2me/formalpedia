-- Prove2me | Theorems.hex_28.hex_61.Thm_Kyprianou_Ch05_indexOnePassageLimitFromRatiosV1
-- name    : Kyprianou.Ch05.indexOnePassageLimitFromRatiosV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:00:10.113158+00:00
-- url     : https://prove2.me/theorems/28615c77-aa98-45ad-805b-6f860b4314d2
-- title:
--   Index-one passage concentration from the normalised tail and potential limits
-- statement:
--   Index-one passage concentration from the normalised tail and potential limits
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

theorem Kyprianou.Ch05.indexOnePassageLimitFromRatiosV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (l : Filter Real) (hp : ∀ᶠ x in l, 0 < x)
    (hPhi : ∀ t : Real, 0 < t → 0 < Phi t)
    (hRatio : Tendsto (fun x : Real => Phi (2*(1/x))/Phi (1/x)) l (nhds 2))
    (hCum : ∀ a : Real, 0 < a → Tendsto
      (fun x => ((U 0) (Icc 0 (a*x))).toReal*Phi (1/x)) l
      (nhds (a^(1 : Real)/Real.Gamma (1+(1 : Real))))) :
    ∀ e : Real, 0 < e →
      Tendsto (fun x => (P {w : Omega | PassageFinite Y death x w ∧
      (|Yleft (passageFiniteTime Y death x w) w / x - 1| > e ∨
        passageOvershoot Y death x w / x > e)}).toReal) l (nhds 0) := by sorry
