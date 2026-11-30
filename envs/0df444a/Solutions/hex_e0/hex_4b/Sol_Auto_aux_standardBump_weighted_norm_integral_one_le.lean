-- Prove2me | solution 1 for Auto.aux_standardBump_weighted_norm_integral_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:13:09.194504+00:00
-- url     : https://prove2.me/submissions/6a5d0d54-ebcf-4b53-9cc0-158d97bd836e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d9.hex_57.Thm_Auto_aux_standardBump_weighted_norm_integrable
public import Theorems.hex_98.hex_da.Thm_Auto_aux_standardBump_weighted_abs_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    ∫ x : ℝ, |x| * ‖(standardBump x : ℂ)‖ ≤ 16 := by
  have hleft : Integrable (fun x : ℝ => |x| * ‖(standardBump x : ℂ)‖) :=
    by simpa only [pow_one] using aux_standardBump_weighted_norm_integrable 1
  have hright : Integrable (fun x : ℝ => 4 * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul 4
  calc
    ∫ x : ℝ, |x| * ‖(standardBump x : ℂ)‖ ≤
        ∫ x : ℝ, 4 * (1 + x ^ 2)⁻¹ :=
      integral_mono hleft hright (fun x => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using aux_standardBump_weighted_abs_one x)
    _ = 4 * Real.pi := by
      rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ 16 := by nlinarith [Real.pi_le_four]
end Auto
