-- Prove2me | Theorems.hex_08.hex_e9.Thm_Kyprianou_Ch05_unkilledPassageOriginMassLimitV1
-- name    : Kyprianou.Ch05.unkilledPassageOriginMassLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:19:19.603054+00:00
-- url     : https://prove2.me/theorems/08e970ee-e051-5a2c-9225-b020c0c5fc4e
-- title:
--   The passage origin atom converges to the drift fraction
-- statement:
--   The mass of the joint overshoot and undershoot at the origin converges to drift divided by mean. For zero drift it is bounded by the vanishing creeping probability, and for positive drift exact jump landings are null.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Order.LiminfLimsup
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter ProbabilityTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPassageOriginMassLimitV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (hNonLattice : NonLatticeMeasure (U 0)) :
    Tendsto (fun x : Real => ((Measure.map (fun w =>
      (passageOvershoot Y death x w, passageUndershoot Y Yleft death x w)) P)
        {(0,0)}).toReal) atTop (nhds (d / (∫ w, Y 1 w ∂P))) := by sorry
