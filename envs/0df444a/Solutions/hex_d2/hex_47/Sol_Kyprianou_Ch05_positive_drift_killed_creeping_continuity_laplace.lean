-- Prove2me | solution 1 for Kyprianou.Ch05.positive_drift_killed_creeping_continuity_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:13:56.707267+00:00
-- url     : https://prove2.me/submissions/ea58cde5-54b8-4ed8-b1ba-ed2ca434a11c

import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_ca.hex_ee.Thm_Kyprianou_Ch05_creepingDensityBoundaryPositiveDriftV1
import Theorems.hex_50.hex_89.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoPositiveDriftV1
import Theorems.hex_6b.hex_2b.Thm_Kyprianou_Ch05_killedPotentialRestrictedPositiveOfStrictMonoV1
import Theorems.hex_33.hex_1b.Thm_Kyprianou_Ch05_creepingProbabilityWeightedLaplacePositiveDriftV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal

/-- Positive drift in the killed ladder model gives all interior creeping
observations and their exact Laplace transform, without any jump-activity
or sign condition on the original process's mean. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Yleft : ℝ≥0 → Ω → ℝ) (E : Ω → WithTop ℝ≥0)
    (η d : ℝ) (Pi : Measure ℝ) (K : ℝ → ℝ)
    (hY : IsKilledSubordinator P Y E η)
    (hK : IsKilledLaplaceTriplet η d Pi K)
    (hLap : ∀ (t : ℝ≥0) (β : ℝ), 0 ≤ β →
      (∫ w, Real.exp (-β * Y t w) ∂P) = Real.exp (-(t : ℝ) * (K β - η)))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hd : 0 < d) :
    let p := creepingProbability P Y E
    ContinuousOn p (Ioi 0) ∧
    Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    ∀ β : ℝ, 0 < β →
      IntegrableOn (fun a => Real.exp (-β * a) * p a) (Ioi 0) ∧
      (∫ a in Ioi (0 : ℝ), Real.exp (-β * a) * p a ∂volume) = d / K β := by
  let p := creepingProbability P Y E
  obtain ⟨U, hU⟩ := canonicalKilledPotentialFamilyV1 P Y E η hY
  obtain ⟨u, huC, huP, _, hu, hu0⟩ := creepingDensityBoundaryPositiveDriftV1
    P Y Yleft E η d Pi K hY hK hLap hLeft hd U hU
  have hpC : ContinuousOn p (Ioi 0) :=
    (continuousOn_const.mul huC : ContinuousOn (fun a => d * u a) (Ioi 0)).congr
      (fun a ha => hu a ha)
  have hp0 : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlim := tendsto_const_nhds (x := d) |>.mul hu0
    have hval : d * (1 / d) = 1 := by field_simp [hd.ne']
    rw [hval] at hlim
    exact hlim.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun a ha => (hu a ha).symm)
  have hUs := killedPotentialRestrictedPositiveOfStrictMonoV1 P Y E η hY
    (killedSubordinatorStrictMonoPositiveDriftV1 P Y E η d Pi K hY hK hLap hd) U hU
  refine ⟨hpC, hp0, ?_⟩
  intro β hβ
  have hKi : 0 < K β := by
    rw [hK.2.2.2.2 β hβ.le]
    have hJ : 0 ≤ ∫ z in Ioi (0 : ℝ), (1 - Real.exp (-β * z)) ∂Pi := by
      apply integral_nonneg_of_ae
      filter_upwards [self_mem_ae_restrict (μ := Pi) measurableSet_Ioi] with z hz
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by have hz' : 0 < z := hz; nlinarith))
    have hη := hK.1
    have hdβ := mul_pos hd hβ
    linarith
  let f : ℝ → ℝ := fun a => Real.exp (-β * a) * p a
  let V := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  have hfC : ContinuousOn f (Ioi 0) :=
    (by fun_prop : Continuous fun a : ℝ => Real.exp (-β * a)).continuousOn.mul hpC
  have hf : AEStronglyMeasurable f V := hfC.aestronglyMeasurable measurableSet_Ioi
  have hfn : 0 ≤ᵐ[V] f := Filter.Eventually.of_forall fun a =>
    mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hL : (∫⁻ a, ENNReal.ofReal (f a) ∂V) =
      ENNReal.ofReal d * (ENNReal.ofReal (K β))⁻¹ := by
    have hw := creepingProbabilityWeightedLaplacePositiveDriftV1
      P Y Yleft E η d Pi K hY hK hLap hLeft hd U hU β hβ
    rw [hUs, killedPotential_laplaceTransform P Y E η d Pi K hY hK hLap U hU
      0 le_rfl β hβ.le, zero_add] at hw
    simpa only [V, f, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm] using hw
  refine ⟨⟨hf, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hfn, hL]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (by simpa using hKi))
  · change ∫ a, f a ∂V = _
    rw [integral_eq_lintegral_of_nonneg_ae hfn hf, hL, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hd.le, ENNReal.toReal_ofReal hKi.le, div_eq_mul_inv]
