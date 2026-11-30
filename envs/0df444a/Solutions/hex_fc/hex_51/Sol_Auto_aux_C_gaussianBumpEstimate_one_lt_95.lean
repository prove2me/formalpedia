-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpEstimate_one_lt_95
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:42:13.498587+00:00
-- url     : https://prove2.me/submissions/9c0c29a9-d806-48d6-96de-06b409d5d1c9

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b0.hex_a3.Thm_Auto_aux_exp_pi_lt_81
public import Theorems.hex_02.hex_59.Thm_Auto_aux_inv_two_pi_lt_sixth
public import Theorems.hex_95.hex_43.Thm_Auto_aux_C_gaussianBumpEstimate_one_eq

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
    C_gaussianBumpEstimate 1 < 95 := by
  rw [aux_C_gaussianBumpEstimate_one_eq]
  have hbracket : 1 + (2 * Real.pi)⁻¹ < (7 / 6 : ℝ) := by
    nlinarith [aux_inv_two_pi_lt_sixth]
  have hpos : 0 < 1 + (2 * Real.pi)⁻¹ := by positivity
  calc
    Real.exp Real.pi * (1 + (2 * Real.pi)⁻¹) <
        81 * (1 + (2 * Real.pi)⁻¹) :=
      mul_lt_mul_of_pos_right aux_exp_pi_lt_81 hpos
    _ < 81 * (7 / 6 : ℝ) := mul_lt_mul_of_pos_left hbracket (by norm_num)
    _ < 95 := by norm_num
end Auto
