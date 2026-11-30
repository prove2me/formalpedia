-- Prove2me | solution 1 for Kyprianou.Ch05.killedOvershootUnconditionalTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:48:24.97458+00:00
-- url     : https://prove2.me/submissions/72ed911f-57c8-4588-b3e4-a59b75001815

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
import Theorems.hex_a3.hex_2a.Thm_Kyprianou_Ch05_passageExponentGeKillingV1
import Theorems.hex_2a.hex_9a.Thm_Kyprianou_Ch05_passageWeightedPotentialFromFactorV1
import Theorems.hex_4e.hex_fa.Thm_Kyprianou_Ch05_killedPassageFiniteNullMeasurableV1
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real)
    (Phi : Real → Real) (U : Real → Measure Real)
    (hEta : 0 < eta)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
         Real.exp (-(t : Real) * (Phi theta-eta)))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (beta x : ℝ) (hbeta : 0 ≤ beta) (hx : 0 ≤ x) :
    (∫ w in {w : Omega | PassageFinite Y death x w},
       Real.exp (-beta*passageOvershoot Y death x w) ∂P) =
      Phi beta * (∫ z in Ioi x, Real.exp (-beta*(z-x)) ∂(U 0)) := by
  have hp : 0 < Phi beta := hEta.trans_le
    (passageExponentGeKillingV1 eta d Pi Phi hTriplet beta hbeta)
  have hM := passageWeightedPotentialFromFactorV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw 0 beta x le_rfl hbeta hx U hPotential
      (by simpa using hp)
  simp only [zero_add] at hM
  have hN := killedPassageFiniteNullMeasurableV1 P Y death eta hKilled x hx
  have hshift : (∫ w in {w : Omega | PassageFinite Y death x w},
      Real.exp (-beta * passageOvershoot Y death x w) ∂P) =
      Real.exp (beta*x) * exponentialFirstPassageMoment P Y death 0 beta x := by
    rw [← integral_indicator₀ hN]
    unfold exponentialFirstPassageMoment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : PassageFinite Y death x w
    · simp [Set.indicator_apply, hw, passageOvershoot, ← Real.exp_add]
      congr 1 <;> ring
    · simp [Set.indicator_apply, hw]
  have htail : (∫ z in Ioi x, Real.exp (-beta*(z-x)) ∂(U 0)) =
      Real.exp (beta*x) * (∫ z in Ioi x, Real.exp (-beta*z) ∂(U 0)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [← Real.exp_add]
    congr 1 <;> ring
  rw [hshift, hM, htail]
  ring
