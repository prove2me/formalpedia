-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpEstimate_two_lt_124
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:19.410546+00:00
-- url     : https://prove2.me/submissions/441b7a6b-2f4f-4026-8549-d8d85a29b2b4

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b0.hex_a3.Thm_Auto_aux_exp_pi_lt_81
public import Theorems.hex_02.hex_59.Thm_Auto_aux_inv_two_pi_lt_sixth
public import Theorems.hex_3f.hex_d5.Thm_Auto_aux_inv_four_pi_sq_lt_one_36
public import Theorems.hex_68.hex_8f.Thm_Auto_aux_C_gaussianBumpEstimate_two_eq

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
    C_gaussianBumpEstimate 2 < 124 := by
  rw [aux_C_gaussianBumpEstimate_two_eq]
  have hbracket : 1 + 3 * (2 * Real.pi)⁻¹ + (4 * Real.pi ^ 2)⁻¹ <
      (55 / 36 : ℝ) := by
    nlinarith [aux_inv_two_pi_lt_sixth, aux_inv_four_pi_sq_lt_one_36]
  have hpos : 0 < 1 + 3 * (2 * Real.pi)⁻¹ + (4 * Real.pi ^ 2)⁻¹ := by positivity
  calc
    Real.exp Real.pi * (1 + 3 * (2 * Real.pi)⁻¹ + (4 * Real.pi ^ 2)⁻¹) <
        81 * (1 + 3 * (2 * Real.pi)⁻¹ + (4 * Real.pi ^ 2)⁻¹) :=
      mul_lt_mul_of_pos_right aux_exp_pi_lt_81 hpos
    _ < 81 * (55 / 36 : ℝ) := mul_lt_mul_of_pos_left hbracket (by norm_num)
    _ < 124 := by norm_num
end Auto
