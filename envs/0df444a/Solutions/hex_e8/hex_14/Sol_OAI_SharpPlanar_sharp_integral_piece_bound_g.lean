-- Prove2me | solution 1 for OAI.SharpPlanar.sharp_integral_piece_bound_g
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T21:22:43.27431+00:00
-- url     : https://prove2.me/submissions/e7f8b8ed-4b5f-4b66-8a8a-d2c987611126

import Mathlib
import Definitions.hex_29.hex_1d.Def_OAIQ098G362
import Definitions.hex_d0.hex_8f.Def_OAIQ098G365
import Theorems.hex_cd.hex_7b.Thm_OAI_SharpPlanar_b_pos_g
import Theorems.hex_48.hex_9a.Thm_OAI_SharpPlanar_continuousOn_density_g
import Theorems.hex_92.hex_b6.Thm_OAI_SharpPlanar_densityCap_nonneg_g
import Theorems.hex_eb.hex_7e.Thm_OAI_SharpPlanar_h_pos_g
import Theorems.hex_76.hex_52.Thm_OAI_SharpPlanar_kernelMoment_segment_bound_g
import Theorems.hex_30.hex_71.Thm_OAI_SharpPlanar_piece_density_bound_g
import Theorems.hex_4e.hex_3d.Thm_OAI_SharpPlanar_piece_interval_g
import Theorems.hex_d8.hex_23.Thm_OAI_SharpPlanar_segmentEnvelope_integral_bound_g

section
-- module Solutions.OAIQ098_PP.PlanarPacking_Cardinal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Gaussian cardinal functions for planar packing

The cardinal family and Fourier kernel follow the construction in
*A sharp Fourier certificate for planar circle packing* (OpenAI, 2026).
-/

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar

lemma denominator_ne (t : ℝ) : (t : ℂ) + Complex.I * h ≠ 0 := by
  intro he
  have hh := congrArg Complex.im he
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.ofReal_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.zero_im] at hh
  exact (ne_of_gt h_pos_g) hh

lemma continuous_lambda : Continuous lambda := by
  unfold lambda
  fun_prop (disch := intro t; exact mul_ne_zero (by exact_mod_cast b_pos_g.ne') (denominator_ne t))

lemma continuous_z : Continuous z := by
  unfold z
  fun_prop (disch := intro t; exact denominator_ne t)

lemma continuous_kernelMoment (ell : ℕ) (s : ℝ) : Continuous (kernelMoment ell s) := by
  unfold kernelMoment
  exact (continuous_lambda.mul ((continuous_const.mul continuous_z).pow ell)).mul
    (Complex.continuous_exp.comp ((continuous_const.mul continuous_z).mul continuous_const))

lemma piece_integrable (p : CardinalData) (ell j : ℕ) (hj : j < 6) (s : ℝ) :
    IntervalIntegrable (fun t => density p j t * kernelMoment ell s t) volume
      ((j : ℝ)/6) (((j : ℝ)+1)/6) := by
  exact ((continuousOn_density_g p j).mul (continuous_kernelMoment ell s).continuousOn).mono
    (fun _ ht => piece_interval_g hj ht) |>.intervalIntegrable

end SharpPlanar

end OAI
end

section
-- module Solutions.OAIQ098_PP.PlanarPacking_CanonicalRows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar
open IntegerBasis

lemma sharp_integral_piece_bound_g_oai (p : CardinalData) (j : Fin 6) (ell : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    ‖∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6, density p j.val t*kernelMoment ell s t‖ ≤
      (|p.c₀|+|p.d₀|+‖p.x‖)*densityCap j*pieceL j s*(Real.pi*zCap ⟨j.val,by omega⟩)^ell := by
  let w : ℝ := |p.c₀|+|p.d₀|+‖p.x‖
  have hw : 0 ≤ w := by dsimp [w] <;> positivity
  have hlu : (j.val:ℝ)/6 ≤ ((j.val:ℝ)+1)/6 := by linarith
  calc
    _ ≤ ∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6, ‖density p j.val t*kernelMoment ell s t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hlu
    _ ≤ ∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6, (w*densityCap j)*segmentEnvelope j ell s t := by
      apply intervalIntegral.integral_mono_on hlu (piece_integrable p ell j.val j.isLt s).norm
        ((by unfold segmentEnvelope; fun_prop : Continuous (fun t : ℝ => (w*densityCap j)*segmentEnvelope j ell s t)).intervalIntegrable _ _)
      intro t ht
      rw [norm_mul]
      have hd := piece_density_bound_g p j ht
      have hk := kernelMoment_segment_bound_g j ell hs ht
      rw [mul_comm w]
      exact mul_le_mul hd hk (norm_nonneg _) (mul_nonneg (densityCap_nonneg_g _) hw)
    _ = (w*densityCap j)*(∫ t in (j.val:ℝ)/6..((j.val:ℝ)+1)/6, segmentEnvelope j ell s t) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ (w*densityCap j)*(pieceL j s*(Real.pi*zCap ⟨j.val,by omega⟩)^ell) :=
      mul_le_mul_of_nonneg_left (segmentEnvelope_integral_bound_g j ell hs) (mul_nonneg hw (densityCap_nonneg_g _))
    _ = _ := by dsimp [w] <;> ring

end SharpPlanar

end OAI
end

theorem solution : type_of% @OAI.SharpPlanar.sharp_integral_piece_bound_g_oai := @OAI.SharpPlanar.sharp_integral_piece_bound_g_oai
