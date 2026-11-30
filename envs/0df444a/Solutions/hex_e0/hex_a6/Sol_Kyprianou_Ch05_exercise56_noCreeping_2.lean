-- Prove2me | solution 2 for Kyprianou.Ch05.exercise56_noCreeping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:20:55.206974+00:00
-- url     : https://prove2.me/submissions/145fe525-44c7-4582-86c8-32af30ee192a

import Theorems.hex_fc.hex_c2.Thm_Kyprianou_Ch05_stablePositivePassageMassOneV1
import Theorems.hex_97.hex_74.Thm_Kyprianou_Ch05_positivePassageEventNullMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Stable passage event with positive overshoot and undershoot has mass one. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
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
 :
  ∀ x : Real, 0 < x → creepingProbability P Y death x = 0 := by
  intro x hx
  let E : Set Omega := {w | PassageFinite Y death x w ∧
    0 < passageOvershoot Y death x w ∧
    passageOvershoot Y death x w ∈ Ioi 0 ∧
    passageUndershoot Y Yleft death x w ∈ Ioc 0 x}
  have hm : P E = 1 :=
    stablePositivePassageMassOneV1 P Y Yleft death d Pi Phi U alpha
      hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft x hx
  have hn : NullMeasurableSet E P :=
    positivePassageEventNullMeasurableV1 P Y Yleft death hKilled hLeft x hx
  have hc : P Eᶜ = 0 := by
    rw [measure_compl₀ hn (by rw [hm]; exact ENNReal.one_ne_top), hm, measure_univ]
    simp
  have hs : {w : Omega | PassageFinite Y death x w ∧
      passageOvershoot Y death x w = 0} ⊆ Eᶜ := by
    intro w hw he
    exact (ne_of_gt he.2.1) hw.2
  unfold creepingProbability
  rw [le_antisymm ((measure_mono hs).trans_eq hc) bot_le, ENNReal.toReal_zero]
