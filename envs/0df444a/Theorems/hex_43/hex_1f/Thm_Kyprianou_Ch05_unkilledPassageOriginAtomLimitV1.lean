-- Prove2me | Theorems.hex_43.hex_1f.Thm_Kyprianou_Ch05_unkilledPassageOriginAtomLimitV1
-- name    : Kyprianou.Ch05.unkilledPassageOriginAtomLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:57:38.02178+00:00
-- url     : https://prove2.me/theorems/431f08d8-4ccb-5df9-89e7-613ea285a0ac
-- title:
--   Convergence of the joint passage atom at the origin
-- statement:
--   The joint first-passage law's atom at the origin converges to drift divided by the finite positive mean.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Order.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPassageOriginAtomLimitV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (hNonLattice : NonLatticeMeasure (U 0)) :
    Tendsto (fun x : Real =>
      ((Measure.map (fun w => (passageOvershoot Y death x w,
        passageUndershoot Y Yleft death x w)) P) {(0,0)}).toReal)
      atTop (nhds (d / (∫ w, Y 1 w ∂P))) := by sorry
