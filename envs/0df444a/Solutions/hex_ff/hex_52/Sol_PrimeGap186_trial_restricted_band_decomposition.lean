-- Prove2me | solution 1 for PrimeGap186.trial_restricted_band_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:38:07.979507+00:00
-- url     : https://prove2.me/submissions/2f719535-02db-4719-9e3d-2965f6b128f8

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_31.hex_65.Thm_PrimeGap186_finite_poisson_cap_restriction
import Theorems.hex_ba.hex_e4.Thm_PrimeGap186_trial_unrestricted_band_decomposition
open MeasureTheory Set PrimeGap186
open scoped ENNReal
set_option maxHeartbeats 1500000 in
theorem solution :
    let ν := fun k : ℕ => trialPhysicalMeasure.restrict
      {a : FiniteMeasure ℝ | (a : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}
    ∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ n : ℕ,
      let lo := (1/2:ℝ)^(n+1)
      let hi := (1/2:ℝ)^n
      ∃ (B : Measure (FiniteMeasure ℝ)) (μ : FiniteMeasure ℝ),
        (μ : Measure ℝ) = (volume.restrict (Set.Ioc lo (min hi ((k:ℝ)*(trialMesh:ℝ))))).withDensity
          (fun u : ℝ => ENNReal.ofReal (1 / u)) ∧
        (∀ᵐ (b : FiniteMeasure ℝ) ∂B, (b : Measure ℝ) (Set.Ioc lo hi) = 0) ∧
        ∀ g : FiniteMeasure ℝ → ℝ≥0∞, Measurable g →
          (∫⁻ a, g a ∂ν k) = ∫⁻ b, ∫⁻ c, g (c + b) ∂finitePoissonLaw μ ∂B := by
  intro P k hk n lo hi
  obtain ⟨B,hB,hp⟩ := trial_unrestricted_band_decomposition n
  let c := (k:ℝ)*(trialMesh:ℝ)
  let μ := cappedDyadicIntensity (trialLargestCap:ℝ) (-((n:ℤ)+1))
  let ν : FiniteMeasure ℝ := ⟨(μ : Measure ℝ).restrict (Iic c), inferInstance⟩
  let E := {a : FiniteMeasure ℝ | (a : Measure ℝ) (Ioi c) = 0}
  have he : MeasurableSet E :=
    ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe) (measurableSet_singleton 0)
  have hc : 0 ≤ c := by
    unfold c
    have : 0 < (trialMesh:ℝ) := by norm_num [trialMesh]
    positivity
  have hmax : c ≤ (trialLargestCap:ℝ) := by
    have hk' : (k:ℝ) ≤ 68225 := by simp at hk; rcases hk with rfl|rfl|rfl <;> norm_num
    unfold c trialLargestCap
    push_cast
    exact mul_le_mul_of_nonneg_right hk' (by norm_num [trialMesh])
  let w := ENNReal.ofReal (Real.exp ((ν.mass:ℝ) - (μ.mass:ℝ)))
  refine ⟨w • B.restrict E,ν,?_,Measure.ae_smul_measure (ae_restrict_of_ae hB) w,?_⟩
  · have ea : (2:ℝ)^(-((n:ℤ)+1)) = lo := by
      rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, ← one_div] <;> rfl
    have eb : (2:ℝ)^(-((n:ℤ)+1)+1) = hi := by
      rw [show -((n:ℤ)+1)+1 = -(n:ℤ) by omega,zpow_neg,zpow_natCast,← inv_pow,← one_div] <;> rfl
    change ((((volume.restrict (Ioc (0:ℝ) (trialLargestCap:ℝ))).withDensity
      (fun u : ℝ => ENNReal.ofReal (1 / u))).restrict
      (Ioc ((2:ℝ)^(-((n:ℤ)+1))) ((2:ℝ)^(-((n:ℤ)+1)+1)))).restrict (Iic c)) = _
    have hl : 0 < lo := by unfold lo; positivity
    have eq : Iic c ∩ Ioc lo hi ∩ Ioc 0 (trialLargestCap:ℝ) = Ioc lo (min hi c) := by
      ext t
      simp only [mem_inter_iff,mem_Iic,mem_Ioc,le_min_iff]
      constructor
      · rintro ⟨⟨a,b,d⟩,_⟩; exact ⟨b,d,a⟩
      · rintro ⟨a,b,d⟩; exact ⟨⟨d,a,b⟩,hl.trans a,d.trans hmax⟩
    rw [ea,eb,Measure.restrict_restrict measurableSet_Iic,
      restrict_withDensity (measurableSet_Iic.inter measurableSet_Ioc),
      Measure.restrict_restrict (measurableSet_Iic.inter measurableSet_Ioc),eq]
  · intro g hg
    change (∫⁻ a, g a ∂trialPhysicalMeasure.restrict E) = _
    rw [← lintegral_indicator he, hp _ (hg.indicator he),lintegral_smul_measure,
        smul_eq_mul, ← lintegral_const_mul' w _ ENNReal.ofReal_ne_top, ← lintegral_indicator he]
    apply lintegral_congr_ae
    filter_upwards with b
    have ha : Measurable (fun a : FiniteMeasure ℝ => a + b) :=
      (show Measurable (fun a : FiniteMeasure ℝ => (a : Measure ℝ) + (b : Measure ℝ)) from
        measurable_subtype_coe.add measurable_const).subtype_mk
          (p := fun m => IsFiniteMeasure m) (h := fun a => (a+b).property)
    by_cases h : b ∈ E
    · rw [indicator_of_mem h]
      have e (a : FiniteMeasure ℝ) : E.indicator g (a+b) =
          if (a : Measure ℝ) (Ioi c) = 0 then g (a+b) else 0 := by
        change (b : Measure ℝ) (Ioi c) = 0 at h
        simp [Set.indicator,E,FiniteMeasure.toMeasure_add,Measure.add_apply,h]
      simp_rw [e]
      exact finite_poisson_cap_restriction μ ν c hc rfl _ (hg.comp ha)
    · rw [indicator_of_notMem h]
      have e (a : FiniteMeasure ℝ) : E.indicator g (a+b) = 0 := by
        apply indicator_of_notMem
        change (b : Measure ℝ) (Ioi c) ≠ 0 at h
        simp [E,FiniteMeasure.toMeasure_add,Measure.add_apply,h]
      simp [e]
