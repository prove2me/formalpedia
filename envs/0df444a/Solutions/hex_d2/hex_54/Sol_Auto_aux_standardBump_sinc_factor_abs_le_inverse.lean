-- Prove2me | solution 1 for Auto.aux_standardBump_sinc_factor_abs_le_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:25:53.078379+00:00
-- url     : https://prove2.me/submissions/d8deeaac-939e-45cc-9e17-3d23234e082e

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
theorem _root_.solution (i : ℕ) (x : ℝ) (hx : x ≠ 0) :
    |Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)| ≤
      (2 : ℝ) ^ (i + 2) * (Real.pi * |x|)⁻¹ := by
  let a : ℝ := (Real.pi / 4) * ((2 : ℝ)⁻¹) ^ i
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have harg : (Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i = a * x := by
    dsimp [a]
    ring
  rw [harg]
  calc
    |Real.sinc (a * x)| ≤ |a * x|⁻¹ :=
      aux_abs_sinc_le_inv_abs (mul_ne_zero (ne_of_gt ha) hx)
    _ = (a * |x|)⁻¹ := by rw [abs_mul, abs_of_pos ha]
    _ = (2 : ℝ) ^ (i + 2) * (Real.pi * |x|)⁻¹ := by
      dsimp [a]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, pow_add]
      have hpow : (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by
        rw [← mul_pow]
        norm_num
      field_simp
      nlinarith
end Auto
