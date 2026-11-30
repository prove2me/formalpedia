-- Prove2me | solution 1 for Kyprianou.Ch05.killedCreepingMarkedRegenerationPositiveDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:28:49.26416+00:00
-- url     : https://prove2.me/submissions/6d6b2bcd-ad32-4084-b724-15e2d1f4fa42

import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_55.hex_5b.Thm_Kyprianou_Ch05_creepingDiscountKernelV1
import Theorems.hex_9c.hex_a0.Thm_Kyprianou_Ch05_unkilledPathClockFiniteOfPositiveExponentV1
import Theorems.hex_bf.hex_3b.Thm_Kyprianou_Ch05_killedLaplaceExponentDriftLowerBoundV1
import Theorems.hex_50.hex_89.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoPositiveDriftV1
import Theorems.hex_a7.hex_aa.Thm_Kyprianou_Ch05_killedMarkedPassageOriginalDiscountV1
import Theorems.hex_74.hex_5d.Thm_Kyprianou_Ch05_upperCreepingLowerMarkDiscountV1
import Theorems.hex_6c.hex_22.Thm_Kyprianou_Ch05_discountedMarkedRestartIntegralV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Exact killed creeping above a marked lower passage regenerates through the residual spatial gap; the same finite underlying passage-time representative computes the lower marked mass. -/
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
    (hd : 0 < d)
    (r : ℝ) (hr : 0 < r) :
    ∃ s : Omega → NNReal,
      (∀ B : Set ℝ, MeasurableSet B →
        P {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
        ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) else 0 ∂P) ∧
      (∀ x : ℝ, r ≤ x → ∀ B : Set ℝ, MeasurableSet B → B ⊆ Iio x →
        P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
          PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
        ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) *
          ENNReal.ofReal (creepingProbability P Y death (x-Y (s w) w)) else 0 ∂P) := by
  obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  obtain ⟨K,hKm,hK,hKI⟩ := creepingDiscountKernelV1 P Y death eta hKilled T hTm hT E hEm hE
  have hpos : eta < Phi 1 := by
    have h := killedLaplaceExponentDriftLowerBoundV1 eta d Pi Phi hTriplet 1 (by norm_num)
    linarith
  have hfin := unkilledPathClockFiniteOfPositiveExponentV1 P Y death eta Phi hKilled
    hLaplaceLaw hpos r hr.le (fun f => T (r,f)) (fun f => hT r f hr)
  have hStrict := killedSubordinatorStrictMonoPositiveDriftV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hd
  refine ⟨fun w => (T (r,fun t => Y t w)).toNNReal,?_,?_⟩
  · intro B hB
    exact killedMarkedPassageOriginalDiscountV1 P Y death eta hKilled T hTm hT E hEm hE r hr B hB hfin
  · intro x hrx B hB hBx
    rw [upperCreepingLowerMarkDiscountV1 P Y death eta hKilled T hTm hT E hEm hE K hK r x hr hrx B hB]
    exact discountedMarkedRestartIntegralV1 P Y death eta hKilled hStrict T hTm hT E hE K hKm hK hKI
      r x hr hrx B hB hBx hfin
