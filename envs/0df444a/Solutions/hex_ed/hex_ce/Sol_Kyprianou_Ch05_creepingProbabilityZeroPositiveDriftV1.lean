-- Prove2me | solution 1 for Kyprianou.Ch05.creepingProbabilityZeroPositiveDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:30:16.960536+00:00
-- url     : https://prove2.me/submissions/8ab0c82c-ae3f-4552-92b9-359ced782ddf

import Theorems.hex_50.hex_89.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoPositiveDriftV1
import Theorems.hex_1e.hex_7e.Thm_Kyprianou_Ch05_strictPositivePathZeroClockV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

/-- The zero passage clock is zero on survival by strict increase. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hd : 0 < d) :
    creepingProbability P Y death 0 = 1 := by
  have hs := killedSubordinatorStrictMonoPositiveDriftV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hd
  have he : {w | PassageFinite Y death 0 w ∧ passageOvershoot Y death 0 w = 0} =ᵐ[P]
      {w | (0 : WithTop NNReal) < death w} := by
    filter_upwards [hs] with w hw
    apply propext
    have hz : Y 0 w = 0 := congrFun hKilled.1.1.start_zero w
    have hT := strictPositivePathZeroClockV1 (fun t => Y t w) hw hz
    have hk := strictKilledClockFromUnkilledV1 Y death 0 w 0 hT.symm
    change (PassageFinite Y death 0 w ∧ passageOvershoot Y death 0 w = 0) ↔
      (0 : ENNReal) < (death w : ENNReal)
    by_cases hd : (0 : ENNReal) < (death w : ENNReal)
    · rw [if_pos hd] at hk
      have hfin : PassageFinite Y death 0 w := by
        intro h
        rw [h] at hk
        exact (by simp : (⊤ : ENNReal) ≠ 0) hk
      have ht : passageFiniteTime Y death 0 w = 0 := by
        unfold passageFiniteTime
        rw [show strictUpcrossing Y death 0 w = (0 : WithTop NNReal) from hk]
        rfl
      have ho : passageOvershoot Y death 0 w = 0 := by
        unfold passageOvershoot
        rw [ht,hz,sub_zero]
      exact ⟨fun _ => hd, fun _ => ⟨hfin,ho⟩⟩
    · rw [if_neg hd] at hk
      exact ⟨fun h => False.elim (h.1 hk), fun h => False.elim (hd h)⟩
  unfold creepingProbability
  rw [measure_congr he]
  have hv := hKilled.2.2.2.2.1 0
  simp only [NNReal.coe_zero, WithTop.coe_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one] at hv
  rw [hv]
  simp
