-- Prove2me | solution 1 for Auto.aux_abs_sinc_mul_le_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:24:30.486216+00:00
-- url     : https://prove2.me/submissions/52819cba-48cb-439e-a841-9f4b5e267db5

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_16.hex_53.Thm_Auto_aux_abs_sinc_le_inv_abs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {a c : ℝ} (ha : 0 < a) (hc : 2 ≤ c)
    (hca : 2 ≤ c * a) (x : ℝ) :
    |Real.sinc (a * x)| ≤ c * (1 + |x|)⁻¹ := by
  have hden : 0 < 1 + |x| := by positivity
  by_cases hx : |x| ≤ 1
  · calc
      |Real.sinc (a * x)| ≤ 1 := Real.abs_sinc_le_one _
      _ ≤ c * (1 + |x|)⁻¹ := by
        rw [show c * (1 + |x|)⁻¹ = c / (1 + |x|) by field_simp]
        apply (le_div_iff₀ hden).2
        nlinarith
  · have hxone : 1 < |x| := lt_of_not_ge hx
    have hxne : x ≠ 0 := by
      intro h
      subst x
      norm_num at hxone
    calc
      |Real.sinc (a * x)| ≤ |a * x|⁻¹ :=
        aux_abs_sinc_le_inv_abs (mul_ne_zero (ne_of_gt ha) hxne)
      _ = (a * |x|)⁻¹ := by rw [abs_mul, abs_of_pos ha]
      _ = 1 / (a * |x|) := by rw [one_div]
      _ ≤ c / (1 + |x|) := by
        apply (div_le_div_iff₀ (mul_pos ha (abs_pos.mpr hxne)) hden).2
        calc
          1 * (1 + |x|) = 1 + |x| := by ring
          _ ≤ 2 * |x| := by nlinarith
          _ ≤ (c * a) * |x| :=
            mul_le_mul_of_nonneg_right hca (abs_nonneg x)
          _ = c * (a * |x|) := by ring
      _ = c * (1 + |x|)⁻¹ := by field_simp
end Auto
