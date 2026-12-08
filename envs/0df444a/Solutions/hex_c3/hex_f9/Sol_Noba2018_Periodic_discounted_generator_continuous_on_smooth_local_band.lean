-- Prove2me | solution 1 for Noba2018.Periodic.discounted_generator_continuous_on_smooth_local_band
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:45:20.527017+00:00
-- url     : https://prove2.me/submissions/11a7aefa-d25d-4113-8ff5-e23e073d9624

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_43.hex_19.Thm_Noba2018_Periodic_discounted_capped_transition_of_shift
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem levy_quadratic_weight_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    Integrable (fun z : ℝ => min 1 (z^2)) L.ν := by
  refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 L.ν_integrable⟩
  intro z
  positivity

theorem continuous_capped_zero_left_bounded (g : ℝ → ℝ) (hg : Continuous g)
    (a R : ℝ) (hleft : ∀ y ≤ a, g y = 0) :
    ∃ B, 0 ≤ B ∧ ∀ y, ‖g (min y R)‖ ≤ B := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc a R)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 M,le_max_left _ _, fun y => ?_⟩
  by_cases h : min y R ≤ a
  · rw [hleft _ h, norm_zero]
    exact le_max_left _ _
  · exact (hM _ ⟨(lt_of_not_ge h).le,min_le_right _ _⟩).trans (le_max_right _ _)

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hzero : ∀ y ≤ -a, g y = 0) :
    ContinuousOn (discountedGenerator L q g) (Icc 0 R) := by
  let f := fun y : ℝ => g (y-a)
  have hf : ContDiff ℝ 2 f := hg.comp (contDiff_id.sub contDiff_const)
  have hz : ∀ y < 0, f y = 0 := fun y hy => hzero _ (by linarith)
  obtain ⟨C,hC,hB⟩ := generator_integrand_negative_compact_envelope f hz hf.continuous.continuousOn
    a (R+a) ha (by linarith) ((hf.of_le (by norm_num)).contDiffOn)
    2 (Or.inr rfl) (fun _ => hf.contDiffOn)
  let ν := L.ν.restrict (Iio (0 : ℝ))
  have hi : Integrable (fun z : ℝ => C*min 1 (z^2)) ν :=
    (levy_quadratic_weight_integrable L).integrableOn.const_mul C
  have hJump : ContinuousOn (fun y => ∫ z, SpectrallyNegativeLevy.generatorIntegrand f y z ∂ν)
      (Icc a (R+a)) := by
    intro x hx
    apply tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => C*min 1 (z^2)) ?_ ?_ hi ?_
    · filter_upwards with y
      have hm : Measurable (fun z : ℝ => (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) z) :=
        (show Measurable (1 : ℝ → ℝ) from measurable_const).indicator measurableSet_Ioo
      exact (((hf.continuous.measurable.comp (measurable_const.add measurable_id)).sub
        measurable_const).sub ((measurable_const.mul measurable_id).mul hm)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [ae_restrict_mem (μ := L.ν) (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))] with z hz
      simpa only [sq_abs] using hB y hy z hz
    · filter_upwards with z
      have hz : Continuous (fun y => SpectrallyNegativeLevy.generatorIntegrand f y z) :=
        ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous).sub
          ((hf.continuous_deriv (by norm_num)).mul continuous_const |>.mul continuous_const)
      exact hz.continuousAt.continuousWithinAt
  have H : ContinuousOn (discountedGenerator L q f) (Icc a (R+a)) :=
    (((continuous_const.mul (hf.continuous_iteratedDeriv' 2)).continuousOn.add
      ((continuous_const.mul (hf.continuous_deriv (by norm_num))).continuousOn)).add hJump).sub
      ((continuous_const.mul hf.continuous).continuousOn)
  have H' := H.comp (continuous_id.add continuous_const).continuousOn
    (show MapsTo (fun x : ℝ => x+a) (Icc 0 R) (Icc a (R+a)) from fun x hx =>
      ⟨le_add_of_nonneg_left hx.1,add_le_add_left hx.2 _⟩)
  apply H'.congr
  intro x hx
  exact (generator_translate_test L g q a x).symm
