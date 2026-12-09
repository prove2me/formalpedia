-- Prove2me | solution 1 for Noba2021.Bridges.centeredIndependentNoiseError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:39:21.792227+00:00
-- url     : https://prove2.me/submissions/1f48253d-ca6a-4c1a-8a7a-06daa3ebd140

import Theorems.hex_15.hex_54.Thm_Noba2021_Bridges_centeredPerturbationTaylorBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w d : ℝ → ℝ) (x C : ℝ) (L : NNReal) (hw : LipschitzWith L w) (hC : 0 ≤ C)
    (hμ : Integrable (fun y : ℝ => y) μ) (hν : Integrable (fun y : ℝ => y) ν)
    (hE : ∫ y, y ∂ν = 0) (hV : Integrable (fun y : ℝ => y^2) ν)
    (hT : ∀ s y, |w (s+y)-w s-d s*y| ≤ C*y^2) :
    |(∫ p : ℝ × ℝ, w (x+p.1+p.2) ∂(μ.prod ν))-
      (∫ y, w (x+y) ∂μ)| ≤ C*(∫ y, y^2 ∂ν) := by
  let F (p : ℝ × ℝ) := w (x+p.1+p.2)
  let G (y : ℝ) := w (x+y)
  have hf : Measurable w := hw.continuous.measurable
  have H (s : ℝ) : |w (x+s)| ≤ |w x|+(L:ℝ)*|s| := by
    have hh := hw.norm_sub_le (x+s) x
    simp only [Real.norm_eq_abs,add_sub_cancel_left] at hh
    linarith [abs_sub_abs_le_abs_sub (w (x+s)) (w x)]
  have hFi : Integrable F (μ.prod ν) := by
    have h₁ : Integrable (fun p : ℝ × ℝ => |p.1|) (μ.prod ν) := hμ.abs.comp_fst ν
    have h₂ : Integrable (fun p : ℝ × ℝ => |p.2|) (μ.prod ν) := hν.abs.comp_snd μ
    refine ((integrable_const |w x|).add ((h₁.add h₂).const_mul (L:ℝ))).mono' ?_ ?_
    · exact (hf.comp ((measurable_const.add measurable_fst).add measurable_snd)).aestronglyMeasurable
    · refine Eventually.of_forall (fun p => ?_)
      change ‖w (x+p.1+p.2)‖ ≤ |w x|+(L:ℝ)*(|p.1|+|p.2|)
      rw [Real.norm_eq_abs,add_assoc]
      exact (H _).trans (add_le_add_right (mul_le_mul_of_nonneg_left (abs_add_le ..) L.coe_nonneg) _)
  have hGi : Integrable G μ :=
    ((integrable_const |w x|).add (hμ.abs.const_mul (L:ℝ))).mono'
      (hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (fun y => by change ‖w (x+y)‖ ≤ |w x|+(L:ℝ)*|y|; rw [Real.norm_eq_abs]; exact H y))
  have hDiff (y : ℝ) :
      ‖(∫ z, F (y,z) ∂ν)-G y‖ ≤ C*(∫ z, z^2 ∂ν) := by
    rw [Real.norm_eq_abs]
    exact Noba2021.Bridges.centeredPerturbationTaylorBound ν w (x+y) (d (x+y))
      C hC hf hν hE hV (hT (x+y))
  change |(∫ p, F p ∂(μ.prod ν))-(∫ y, G y ∂μ)| ≤ _
  rw [integral_prod _ hFi,← integral_sub hFi.integral_prod_left hGi,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y : ℝ, C*(∫ z, z^2 ∂ν) ∂μ :=
      norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall hDiff)
    _ = _ := by rw [integral_const,probReal_univ,one_smul]
