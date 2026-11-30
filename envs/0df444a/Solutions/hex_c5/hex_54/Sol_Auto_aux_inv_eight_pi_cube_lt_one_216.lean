-- Prove2me | solution 1 for Auto.aux_inv_eight_pi_cube_lt_one_216
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:33:50.696184+00:00
-- url     : https://prove2.me/submissions/d0e187e6-e4f8-4630-852d-15dc0248fde8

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
theorem _root_.solution :
    (8 * Real.pi ^ 3)⁻¹ < (1 / 216 : ℝ) := by
  have hpiSq : 9 < Real.pi ^ 2 := by
    have h : (3 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ Real.pi_gt_three (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hpiCube : 27 < Real.pi ^ 3 := by
    calc
      27 = 9 * 3 := by norm_num
      _ < 9 * Real.pi := mul_lt_mul_of_pos_left Real.pi_gt_three (by norm_num)
      _ < Real.pi ^ 2 * Real.pi := mul_lt_mul_of_pos_right hpiSq Real.pi_pos
      _ = Real.pi ^ 3 := by ring
  calc
    (8 * Real.pi ^ 3)⁻¹ < (216 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by norm_num)).mpr (by nlinarith)
    _ = 1 / 216 := by norm_num
end Auto
