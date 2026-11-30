-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_zero_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:25:10.276861+00:00
-- url     : https://prove2.me/submissions/a945ce93-bf34-4c68-a022-d257038fe31f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_16.hex_65.Thm_Auto_constantGaussianBumpEstimate
public import Theorems.hex_4d.hex_17.Thm_Auto_aux_C_faaDiBruno_nonneg
public import Theorems.hex_4f.hex_4b.Thm_Auto_aux_C_faaDiBruno_zero_le
public import Theorems.hex_04.hex_6b.Thm_Auto_aux_C_secondGaussianEstimate_zero_eq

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
    C_secondGaussianEstimate 0 < (2 : ℝ) ^ 16 := by
  rw [aux_C_secondGaussianEstimate_zero_eq]
  have hG0 : C_gaussianBumpEstimate 0 ≤ 81 :=
    (constantGaussianBumpEstimate 0).2.1.le
  have hF0 : C_faaDiBruno 0 ≤ 72 := aux_C_faaDiBruno_zero_le
  calc
    8 * C_gaussianBumpEstimate 0 * C_faaDiBruno 0 =
        8 * (C_gaussianBumpEstimate 0 * C_faaDiBruno 0) := by ring
    _ ≤ 8 * (81 * 72) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hG0 hF0 (aux_C_faaDiBruno_nonneg 0)
          (by norm_num : (0 : ℝ) ≤ 81)) (by norm_num)
    _ < (65536 : ℝ) := by norm_num
    _ = (2 : ℝ) ^ 16 := by norm_num
end Auto
