-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_generator_perturbation_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:51:55.819812+00:00
-- url     : https://prove2.me/submissions/ad5d15a5-2347-4077-a857-9c20a0f39dfc

import Theorems.hex_b6.hex_36.Thm_LoeffenRenaud2010_Bridges_actual_uniform_generator_error_bound
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal ContDiff
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (w f : ℝ → ℝ) (hw : ContDiff ℝ 2 w) (hf : ContDiff ℝ 2 f)
    (q ε B x : ℝ) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hx : x ≤ B)
    (h₀ : ∀ t ≤ B, |f t-w t| ≤ ε)
    (h₁ : ∀ t ≤ B, |deriv f t-deriv w t| ≤ ε)
    (h₂ : ∀ t ≤ B, |deriv (deriv f) t-deriv (deriv w) t| ≤ ε)
    (hIw : X.GeneratorIntegrable w x) :
    X.GeneratorIntegrable f x ∧
    X.generator f x-q*f x ≤ X.generator w x-q*w x +
      ε*(X.σ^2/2 + |X.c| + 2*(∫ y in Iio (0:ℝ), min 1 (y^2) ∂X.ν) + q) := by
  let g := f-w
  let μ := X.ν.restrict (Iio (0:ℝ))
  have hg : ContDiff ℝ 2 g := hf.sub hw
  have hd : deriv g = deriv f-deriv w := by
    funext y
    exact deriv_sub (hf.differentiable (by norm_num) y) (hw.differentiable (by norm_num) y)
  have hdf : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f from hf).deriv'
  have hdw : ContDiff ℝ 1 (deriv w) := (show ContDiff ℝ (1+1) w from hw).deriv'
  have hd₂ : deriv (deriv g) = deriv (deriv f)-deriv (deriv w) := by
    rw [hd]
    funext y
    exact deriv_sub (hdf.differentiable (by norm_num) y) (hdw.differentiable (by norm_num) y)
  have H := LoeffenRenaud2010.Bridges.actual_uniform_generator_error_bound g hg ε B hε h₀
      (fun t ht => by rw [hd₂]; exact h₂ t ht) x hx
  let W := SpectrallyNegativeLevy.generatorIntegrand w x
  let F := SpectrallyNegativeLevy.generatorIntegrand f x
  let G := SpectrallyNegativeLevy.generatorIntegrand g x
  let M := fun y : ℝ => min 1 (y^2)
  have hK : (fun y => F y-W y)=G := by
    funext y
    dsimp [F,W,G,SpectrallyNegativeLevy.generatorIntegrand]
    rw [hd]
    dsimp [g]
    ring
  have hM : Integrable M μ := by
    have HI : Integrable M X.ν :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((measurable_const.min (measurable_id.pow_const (2 : ℕ)) (α := ℝ)).aestronglyMeasurable)
        (Eventually.of_forall (fun _ => le_min zero_le_one (sq_nonneg _)))).1 X.ν_integrable.ne
    exact HI.integrableOn
  have hGM : Measurable G := by
    unfold G SpectrallyNegativeLevy.generatorIntegrand
    exact ((hg.continuous.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).sub
      ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo))
  have hGI : Integrable G μ :=
    (hM.const_mul (2*ε)).mono' hGM.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Iio).mono fun y hy => H y hy)
  have hGint : (∫ y, G y ∂μ) ≤ 2*ε*(∫ y, M y ∂μ) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hGI (hM.const_mul _) ?_
    filter_upwards [ae_restrict_mem (μ := X.ν) measurableSet_Iio] with y hy
    exact (by simpa only [Real.norm_eq_abs] using (le_abs_self (G y)).trans (by simpa [Real.norm_eq_abs] using H y hy))
  have hF : F = fun y => W y+G y := by
    funext y
    have H' := congrFun hK y
    linarith
  have hW : Integrable W μ := hIw
  have hFi : Integrable F μ := by
    rw [hF]
    exact hW.add hGI
  refine ⟨hFi,?_⟩
  have hJ : (∫ y, F y ∂μ) = (∫ y, W y ∂μ)+(∫ y, G y ∂μ) := by
    rw [hF,integral_add hW hGI]
  have h₂' : iteratedDeriv 2 f x-iteratedDeriv 2 w x ≤ ε := by
    simp only [show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact (le_abs_self _).trans (h₂ x hx)
  have hDr : X.c*(deriv f x-deriv w x) ≤ |X.c| * ε := (le_abs_self (X.c*(deriv f x-deriv w x))).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h₁ x hx) (abs_nonneg _))
  have hDisc := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (h₀ x hx)) hq
  have hGauss := mul_le_mul_of_nonneg_left h₂' (show 0 ≤ X.σ^2/2 by positivity)
  change X.σ^2/2*iteratedDeriv 2 f x+X.c*deriv f x+(∫ y, F y ∂μ)-q*f x ≤
    X.σ^2/2*iteratedDeriv 2 w x+X.c*deriv w x+(∫ y, W y ∂μ)-q*w x+
      ε*(X.σ^2/2+|X.c|+2*(∫ y, M y ∂μ)+q)
  rw [hJ]
  nlinarith
