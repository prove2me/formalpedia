-- Prove2me | solution 1 for Kyprianou.Ch05.exercise58_tailRatioLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:20:29.107578+00:00
-- url     : https://prove2.me/submissions/5a132ecc-3c3b-4eaa-aa4e-3212df16e1ff

import Mathlib
import Theorems.hex_4b.hex_10.Thm_Kyprianou_Ch05_exercise58_conditionalOvershootLaplace
import Theorems.hex_4e.hex_75.Thm_Kyprianou_Ch05_WorkerF_normalizedPotentialTailTransformLimit
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

/-- Exercise 5.8, full five parts including the alpha=0 escape case. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d alpha : Real) (Pi : Measure Real)
    (Phi : Real → Real) (U : Real → Measure Real)
    (hEta : 0 < eta)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
         Real.exp (-(t : Real) * (Phi theta-eta)))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hClassL : IsTailRatioClassL (U 0) alpha)
    (hExtMoment : IntegrableOn
      (fun z : Real => Real.exp (alpha*z)-1) (Set.Ioi 0) Pi)
    (hExtendedPhi : Phi (-alpha) = eta-d*alpha +
      ∫ z in Set.Ioi (0 : Real),
         (1-Real.exp (alpha*z)) ∂Pi)
 :
  (∀ beta : Real, 0 ≤ beta →
     Tendsto
       (fun x : Real => conditionalOvershootTransform P Y death beta x)
       atTop
       (nhds (if beta = 0 then 1
          else (Phi beta / eta) * (alpha / (alpha+beta)))))
 := by
  intro beta hbeta
  have h := Kyprianou.Ch05.WorkerF.normalizedPotentialTailTransformLimit
    (U 0) alpha beta hClassL hbeta
  have hPhi0 : Phi 0 = eta := by
    rw [hTriplet.2.2.2.2 0 le_rfl]
    simp
  have hConst : Tendsto (fun _ : ℝ => Phi beta / eta)
      atTop (nhds (Phi beta / eta)) := tendsto_const_nhds
  have hL := hConst.mul h
  have heq : ∀ᶠ x : ℝ in atTop,
      (Phi beta / eta) *
        ((∫ z in Set.Ioi x, Real.exp (-beta*(z-x)) ∂(U 0)) /
          (U 0 (Set.Ioi x)).toReal) =
      conditionalOvershootTransform P Y death beta x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [exercise58_conditionalOvershootLaplace
      P Y death eta d alpha Pi Phi U hEta hKilled hTriplet hLaplaceLaw
      hPotential hClassL hExtMoment hExtendedPhi beta x hbeta hx]
    have hHx := hClassL.2.2.2.2.1 x hx
    field_simp [ne_of_gt hEta, ne_of_gt hHx] <;> ring
  have hL' := hL.congr' heq
  by_cases hb : beta = 0
  · subst beta
    simpa [hPhi0, ne_of_gt hEta] using hL'
  · simpa [hb] using hL'
