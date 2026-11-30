-- Prove2me | solution 1 for Auto.aux_norm_fourierPhase_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:18:01.349644+00:00
-- url     : https://prove2.me/submissions/7a2350cb-be00-41f0-9554-095ae9cb4afd

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (xi y : ℝ) :
    ‖(Real.fourierChar (xi * y)).1 - 1‖ ≤ 2 * Real.pi * |xi| * |y| := by
  rw [Real.fourierChar_apply]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (xi * y))
  rw [show ((2 * Real.pi * (xi * y) : ℝ) : ℂ) * Complex.I =
      Complex.I * ((2 * Real.pi * (xi * y) : ℝ) : ℂ) by ring]
  rw [Real.norm_eq_abs] at h
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos Real.pi_pos] at h
  norm_num at h
  simpa [mul_assoc, mul_left_comm, mul_comm] using h
end Auto
