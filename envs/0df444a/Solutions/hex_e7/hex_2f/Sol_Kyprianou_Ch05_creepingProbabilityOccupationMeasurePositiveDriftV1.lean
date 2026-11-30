-- Prove2me | solution 1 for Kyprianou.Ch05.creepingProbabilityOccupationMeasurePositiveDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:56.106531+00:00
-- url     : https://prove2.me/submissions/53f2fa39-677d-436c-a749-e570d4d36c61

import Theorems.hex_33.hex_1b.Thm_Kyprianou_Ch05_creepingProbabilityWeightedLaplacePositiveDriftV1
import Theorems.hex_d8.hex_ff.Thm_Kyprianou_Ch05_creepingProbabilityPositivePartMeasurableV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

/-- The creeping mass density times Lebesgue measure equals drift times the killed potential measure on strictly positive levels, by uniqueness of the finite positive Laplace transforms. -/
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
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U) :
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (creepingProbability P Y death x)) =
      ENNReal.ofReal d • (U 0).restrict (Ioi 0) := by
  classical
  let p := creepingProbability P Y death
  let M := (volume : Measure ℝ).restrict (Ioi 0)
  let g := fun x : ℝ => ENNReal.ofReal (if 0 < x then p x else 0)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    (creepingProbabilityPositivePartMeasurableV1 P Y death eta hKilled)
  have he : M.withDensity (fun x => ENNReal.ofReal (p x)) = M.withDensity g := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simp [g,show 0 < x from hx]
  rw [he]
  apply measureEqOfFinitePositiveLaplace
  · intro θ hθ
    rw [lintegral_withDensity_eq_lintegral_mul _ hg (by fun_prop)]
    have hle : (∫⁻ x, (g * (fun x => ENNReal.ofReal (Real.exp (-θ*x)))) x ∂M) ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (-θ*x)) ∂M := by
      apply lintegral_mono
      intro x
      have hb : g x ≤ 1 := by
        by_cases hx : 0 < x
        · simpa [g,hx] using ENNReal.ofReal_le_ofReal
            (creepingProbabilityRangeV1 P Y death x).2
        · simp [g,hx]
      exact mul_le_of_le_one_left' hb
    exact lt_of_le_of_lt hle ((lintegral_ofReal_le_lintegral_enorm _).trans_lt
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0).hasFiniteIntegral)
  · intro θ hθ
    rw [lintegral_withDensity_eq_lintegral_mul _ hg (by fun_prop),lintegral_smul_measure]
    have hl := creepingProbabilityWeightedLaplacePositiveDriftV1 P Y Yleft death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw hLeft hd U hPotential θ hθ
    change _ = ENNReal.ofReal d * _
    rw [← hl]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simp [g,p,show 0 < x from hx]
