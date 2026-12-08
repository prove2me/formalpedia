-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalSmoothRightAverage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:53:09.108479+00:00
-- url     : https://prove2.me/submissions/2c2f2b6d-e815-4403-aff8-7c5dbda7de5d

import Theorems.hex_99.hex_7e.Thm_Noba2018_Periodic_smooth_one_sided_probability_average
import Theorems.hex_18.hex_ef.Thm_Noba2018_Periodic_deriv_positive_compact_average
import Theorems.hex_57.hex_61.Thm_Noba2018_Periodic_discounted_generator_commutes_with_positive_compact_average
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem truncatedContinuousHalfline (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hz : ∀ t < 0, f t = 0) :
    Measurable f ∧ LocallyIntegrable f volume := by
  let G := fun x => f (max 0 x)
  have hG : Continuous G := by
    rw [← continuousOn_univ]
    exact hf.comp (continuous_const.max continuous_id).continuousOn
      (fun x _ => mem_Ici.2 (le_max_left _ _))
  have he : (Ici 0).indicator G = f := by
    funext x
    by_cases h : 0 ≤ x
    · simp [G,h]
    · simp [h,hz x (lt_of_not_ge h)]
  rw [← he]
  exact ⟨hG.measurable.indicator measurableSet_Ici,
    hG.locallyIntegrable.indicator measurableSet_Ici⟩

private theorem integrableShiftOnCompact
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ) (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b)
    (f : ℝ → ℝ) (hfm : Measurable f) (hCont : ContinuousOn f (Ici 0))
    (hzero : ∀ y < 0, f y = 0) : Integrable (fun s => f (x+s)) μ := by
  let B := max 0 (x+b)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    (hCont.mono fun y hy => hy.1)
  have hC0 := (norm_nonneg _).trans (hC 0 ⟨le_rfl,le_max_left _ _⟩)
  apply Integrable.of_bound ((hfm.comp (measurable_const.add measurable_id)).aestronglyMeasurable) C
  filter_upwards [hμ] with s hs
  by_cases h : 0 ≤ x+s
  · exact hC _ ⟨h,(add_le_add_right hs.2 x).trans (le_max_right _ _)⟩
  · simp [hzero _ (lt_of_not_ge h),hC0]

/-- A positive, smooth compact shift average preserves the classical
generator sign and gradient constraint. No positive inspection rate or
integrable negative first moment is needed. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (q ε : ℝ) (he : 0 < ε)
    (hf0 : ∀ t, 0 ≤ f t) (hfM : Monotone f) (hfz : ∀ t < 0, f t = 0)
    (hfC : ContinuousOn f (Ici 0)) (hfS : KLP2012.SufficientlySmooth X f)
    (hfG : ∀ t > 0, discountedGenerator X q f t ≤ 0)
    (hf' : ∀ t > 0, 1 ≤ deriv f t) :
    ∃ (μ : Measure ℝ) (g : ℝ → ℝ), IsProbabilityMeasure μ ∧
      (∀ᵐ s ∂μ, s ∈ Icc ε (2*ε)) ∧ (∀ t, g t = ∫ s, f (t+s) ∂μ) ∧
      ContDiff ℝ 2 g ∧ Monotone g ∧ (∀ t, 0 ≤ g t) ∧ (∀ t ≤ -(3*ε), g t = 0) ∧
      (∀ t ≥ 0, discountedGenerator X q g t ≤ 0) ∧ (∀ t ≥ 0, 1 ≤ deriv g t) := by
  obtain ⟨hfm,hfi⟩ := truncatedContinuousHalfline f hfC hfz
  obtain ⟨μ,hprob,hμ,hsmooth⟩ := smooth_one_sided_probability_average ε he f hfi
  letI : IsProbabilityMeasure μ := hprob
  let g := fun t => ∫ s, f (t+s) ∂μ
  have hi (t : ℝ) : Integrable (fun s => f (t+s)) μ :=
    integrableShiftOnCompact μ ε (2*ε) t hμ f hfm hfC hfz
  refine ⟨μ,g,hprob,hμ,fun _ => rfl,hsmooth,?_,?_,?_,?_,?_⟩
  · intro x y hxy
    exact integral_mono (hi x) (hi y) (fun s => hfM (add_le_add_left hxy s))
  · intro t
    exact integral_nonneg fun s => hf0 (t+s)
  · intro t ht
    change (∫ s, f (t+s) ∂μ) = 0
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [hμ] with s hs
    exact hfz _ (by linarith [hs.2])
  · intro t ht
    rw [(discounted_generator_commutes_with_positive_compact_average X μ ε (2*ε) t q
      (by linarith) hμ (by linarith) f hfm hfz hfC hfS g (fun _ => rfl)).2.2]
    apply integral_nonpos_of_ae
    filter_upwards [hμ] with s hs
    exact hfG _ (by linarith [hs.1])
  · intro t ht
    have hc : ContDiffOn ℝ 1 f (Ioi 0) := by
      by_cases h : X.BoundedVariation
      · exact hfS.1 h
      · exact (hfS.2 h).of_le (by norm_num)
    have hcont := hc.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    let B := fun y : ℝ => if y ∈ Ioi (0 : ℝ) then deriv f y else 0
    have hBm : Measurable B := hcont.measurable_piecewise continuousOn_const measurableSet_Ioi
    have hB : Integrable (fun s => deriv f (t+s)) μ := by
      obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hcont.mono (show Icc (t+ε) (t+2*ε) ⊆ Ioi 0 from fun z hz => by
          have HH := hz.1; change 0 < z; linarith))
      have hEq : (fun s => B (t+s)) =ᵐ[μ] (fun s => deriv f (t+s)) := by
        filter_upwards [hμ] with s hs
        have hp : 0 < t+s := by linarith [hs.1]
        change (if t+s ∈ Ioi (0 : ℝ) then deriv f (t+s) else 0) = deriv f (t+s)
        exact if_pos (show t+s ∈ Ioi (0 : ℝ) from hp)
      have hMeas : AEStronglyMeasurable (fun s => deriv f (t+s)) μ :=
        (hBm.comp (measurable_const.add measurable_id)).aestronglyMeasurable.congr hEq
      apply Integrable.of_bound hMeas C
      filter_upwards [hμ] with s hs
      exact hC (t+s) ⟨add_le_add_right hs.1 t,add_le_add_right hs.2 t⟩
    have hAvg := deriv_positive_compact_average μ ε (2*ε) t hμ (by linarith) f hc
    change deriv g t = _ at hAvg
    rw [hAvg]
    calc
      1 = ∫ _ : ℝ, (1 : ℝ) ∂μ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) hB (by
        filter_upwards [hμ] with s hs
        exact hf' _ (by linarith [hs.1]))


