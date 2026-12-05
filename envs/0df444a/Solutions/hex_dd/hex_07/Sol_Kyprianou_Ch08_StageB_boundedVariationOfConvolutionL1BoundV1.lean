-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.boundedVariationOfConvolutionL1BoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:08:29.168899+00:00
-- url     : https://prove2.me/submissions/a542eaf2-64cb-419f-8df5-af4cae164a67

import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ) (hf : Measurable f) (hg : Integrable g volume)
    (L : ℝ) (hL : ∀ x, |f x| ≤ L) (hV : BoundedVariationOn f univ) :
    eVariationOn (fun x : ℝ => ∫ y, f (x-y) * g y) univ ≤
      ENNReal.ofReal (((eVariationOn f univ).toReal) * ∫ y, |g y|) := by
  let F := fun x : ℝ => ∫ y, f (x-y) * g y
  let V := eVariationOn f (univ : Set ℝ)
  have hInt (x : ℝ) : Integrable (fun y => f (x-y) * g y) volume := by
    apply (hg.norm.const_mul L).mono' ((hf.comp (by fun_prop)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    exact ae_of_all _ (fun y => by
      change ‖f (x-y) * g y‖ ≤ L * ‖g y‖
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))
  apply iSup_le
  rintro ⟨n, u, hu, hmem⟩
  let G := fun i y => |f (u (i+1)-y) - f (u i-y)| * |g y|
  have hGi (i : ℕ) : Integrable (G i) volume := by
    have h := ((hInt (u (i+1))).sub (hInt (u i))).norm
    convert h using 1
    ext y
    simp only [G, Pi.sub_apply, Real.norm_eq_abs, ← sub_mul, abs_mul]
  have hDiff (i : ℕ) : |F (u (i+1)) - F (u i)| ≤ ∫y, G i y := by
    dsimp [F]
    rw [← integral_sub (hInt (u (i+1))) (hInt (u i))]
    have h := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
      (fun y => f (u (i+1)-y) * g y - f (u i-y)*g y)
    simpa only [G, Real.norm_eq_abs, ← sub_mul, abs_mul] using h
  have hPart (y : ℝ) : ∑ i ∈ Finset.range n, |f (u (i+1)-y) - f (u i-y)| ≤ V.toReal := by
    have hu' : Monotone (fun i => u i-y) := fun i j hij => sub_le_sub_right (hu hij) _
    have hv := eVariationOn.sum_le (f := f) (s := (univ : Set ℝ)) (n := n) hu' (fun _ => mem_univ _)
    simp only [edist_dist, Real.dist_eq] at hv
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at hv
    exact (ENNReal.ofReal_le_iff_le_toReal hV).1 hv
  have hBound : (∑ i ∈ Finset.range n, ∫ y, G i y) ≤ V.toReal * ∫ y, |g y| := by
    rw [← integral_finsetSum _ (fun i _ => hGi i), ← integral_const_mul]
    apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hGi i))
      (by simpa only [Real.norm_eq_abs] using hg.norm.const_mul V.toReal)
    filter_upwards with y
    simp only [G, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hPart y) (abs_nonneg _)
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact (Finset.sum_le_sum (fun i _ => hDiff i)).trans hBound


