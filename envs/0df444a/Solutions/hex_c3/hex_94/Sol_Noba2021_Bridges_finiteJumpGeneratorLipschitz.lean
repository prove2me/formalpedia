-- Prove2me | solution 1 for Noba2021.Bridges.finiteJumpGeneratorLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:23:29.547851+00:00
-- url     : https://prove2.me/submissions/273a6da0-9624-4aea-9d0b-814f4171aa96

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable (fun z : ℝ => z) ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) :
    let J (x : ℝ) := ∫ z, w (x+z)-w x ∂ν
    (∀ x, Integrable (fun z => w (x+z)-w x) ν) ∧
    LipschitzWith (2*L*(ν univ).toNNReal) J := by
  dsimp only
  let J (x : ℝ) := ∫ z, w (x+z)-w x ∂ν
  have H (x : ℝ) : Integrable (fun z => w (x+z)-w x) ν := by
    refine (hν.abs.const_mul (L:ℝ)).mono'
      ((hw.continuous.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs,add_sub_cancel_left] using hw.norm_sub_le (x+z) x)
  refine ⟨H,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq,Real.dist_eq]
  change |J x-J y|≤((2*L*(ν univ).toNNReal:ℝ≥0):ℝ)*|x-y|
  have he := integral_sub (H x) (H y)
  change (∫ z, (w (x+z)-w x)-(w (y+z)-w y) ∂ν)=J x-J y at he
  rw [← he,← Real.norm_eq_abs]
  have hB (z : ℝ) : ‖(w (x+z)-w x)-(w (y+z)-w y)‖≤2*(L:ℝ)*|x-y| := by
    rw [show (w (x+z)-w x)-(w (y+z)-w y)=
        (w (x+z)-w (y+z))-(w x-w y) by ring,Real.norm_eq_abs]
    have h₁ := hw.norm_sub_le (x+z) (y+z)
    have h₂ := hw.norm_sub_le x y
    rw [Real.norm_eq_abs,Real.norm_eq_abs,show x+z-(y+z)=x-y by ring] at h₁
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h₂
    have H := abs_sub_le (w (x+z)-w (y+z)) 0 (w x-w y)
    simp only [sub_zero,zero_sub,abs_neg] at H
    linarith
  have H' := norm_integral_le_of_norm_le (μ:=ν)
    (f:=fun z => (w (x+z)-w x)-(w (y+z)-w y)) (integrable_const (2*(L:ℝ)*|x-y|))
    (Eventually.of_forall hB)
  rw [integral_const,measureReal_def,smul_eq_mul] at H'
  refine H'.trans_eq ?_
  push_cast
  ring
