-- Prove2me | solution 1 for Auto.aux_standardBump_base_abs_le_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:46:25.490962+00:00
-- url     : https://prove2.me/submissions/7378f49a-7083-425b-aae0-6408d58255d0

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
theorem _root_.solution (x : ℝ) (hx : x ≠ 0) :
    |aux_intervalIndicatorFourier (3 / 4) x| ≤ (Real.pi * |x|)⁻¹ := by
  rw [aux_intervalIndicatorFourier, if_neg hx, abs_div]
  calc
    |Real.sin (2 * Real.pi * (3 / 4) * x)| / |Real.pi * x| ≤
        1 / |Real.pi * x| := by
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = (Real.pi * |x|)⁻¹ := by
      rw [abs_mul, abs_of_pos Real.pi_pos, one_div]
end Auto
