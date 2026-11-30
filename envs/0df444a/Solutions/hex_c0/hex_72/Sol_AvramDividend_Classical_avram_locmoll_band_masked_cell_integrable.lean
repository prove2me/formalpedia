-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_masked_cell_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:40:28.964566+00:00
-- url     : https://prove2.me/submissions/616728a3-3229-42ca-ae7d-edde6d1ad2f6

import Mathlib
import Theorems.hex_03.hex_f1.Thm_AvramDividend_Classical_avram_locmoll_capped_test_global_bounds
import Theorems.hex_6c.hex_b1.Thm_AvramDividend_Classical_avram_locmoll_band_generator_residual_continuous
import Theorems.hex_33.hex_d0.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_measurable
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Bound and integrate the masked source and generator increments. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let f : ℝ → ℝ := fun y => g (min y (R+1))
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
    let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω-rightLimit D t ω
    let A : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
      E (u n (i+1))*f (x+X.X (u n (i+1)) ω-rightLimit D (u n i) ω) -
        E (u n i)*f (Y (u n i) ω) else 0
    let B : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
      (T/((n : ℝ)+1))*E (u n i)*(X.generator g (Y (u n i) ω)-q*g (Y (u n i) ω))
      else 0
    ∀ n i, Integrable (A n i) P ∧ Integrable (B n i) P := by
  classical
  intro f u E Y A B
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨hf, M, K, hM, hK, hbound, hLip⟩ :=
    avram_locmoll_capped_test_global_bounds g hg hZero (R+1) (by linarith)
  let r : ℝ → ℝ := fun y => X.generator g y - q*g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hclip (y : ℝ) : clip y ∈ Icc δ R :=
    ⟨le_max_left _ _, max_le (hδx.trans hxR).le (min_le_left _ _)⟩
  have hrc : ContinuousOn r (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ (hδx.trans hxR) q
  have hrc' : Continuous (r ∘ clip) :=
    hrc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclip
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hrc
  have hLm : 0 ≤ L := (norm_nonneg _).trans (hL δ ⟨le_rfl, (hδx.trans hxR).le⟩)
  have hθm : Measurable (fun ω => (θ ω : WithTop ℝ≥0)) := hstop.measurable'
  have hDm (s : ℝ≥0) : Measurable (fun ω => rightLimit D s ω) :=
    dividendStrategy_rightLimit_measurable D hD.1.1 s
  have hXm (s : ℝ≥0) : Measurable (X.X s) := (X.adapted s).mono (𝓕.le s) le_rfl
  have hYm (s : ℝ≥0) : Measurable (Y s) := (measurable_const.add (hXm s)).sub (hDm s)
  intro n i
  let W : Set Ω := {ω | u n i < θ ω}
  have hW : MeasurableSet W := by
    simpa only [W, WithTop.coe_lt_coe] using
      (measurableSet_lt measurable_const hθm :
        MeasurableSet {ω | ((u n i : ℝ≥0) : WithTop ℝ≥0) < θ ω})
  let a : Ω → ℝ := fun ω =>
    E (u n (i+1))*f (x+X.X (u n (i+1)) ω-rightLimit D (u n i) ω) -
      E (u n i)*f (Y (u n i) ω)
  let b : Ω → ℝ := fun ω =>
    (T/((n : ℝ)+1))*E (u n i)*r (clip (Y (u n i) ω))
  have ha : Measurable a :=
    (measurable_const.mul (hf.measurable.comp
      ((measurable_const.add (hXm _)).sub (hDm _)))).sub
      (measurable_const.mul (hf.measurable.comp (hYm _)))
  have hb : Measurable b := measurable_const.mul (hrc'.measurable.comp (hYm _))
  have hai : Integrable a P := by
    refine (integrable_const (μ := P) (|E (u n (i+1))| *M + |E (u n i)| *M)).mono'
      ha.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ω
    change ‖a ω‖ ≤ _
    dsimp [a]
    calc
      _ ≤ |E (u n (i+1))*f (x+X.X (u n (i+1)) ω-rightLimit D (u n i) ω)| +
          |E (u n i)*f (Y (u n i) ω)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        gcongr <;> apply hbound
  have hbi : Integrable b P := by
    refine (integrable_const (μ := P) (|(T/((n : ℝ)+1))*E (u n i)| *L)).mono'
      hb.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro ω
    change ‖b ω‖ ≤ _
    dsimp [b]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using hL _ (hclip (Y (u n i) ω))) (abs_nonneg _)
  refine ⟨?_, ?_⟩
  · exact hai.indicator hW
  · apply (hbi.indicator hW).congr
    apply Filter.Eventually.of_forall
    intro ω
    by_cases h : u n i < θ ω
    · have hmem := hprefix ω _ h
      simp only [Set.indicator_of_mem (show ω ∈ W from h), B, if_pos h,
        b, r, clip, min_eq_right hmem.2, max_eq_right hmem.1, E, Y]
    · simp only [Set.indicator_of_notMem (show ω ∉ W from h), B, if_neg h]
