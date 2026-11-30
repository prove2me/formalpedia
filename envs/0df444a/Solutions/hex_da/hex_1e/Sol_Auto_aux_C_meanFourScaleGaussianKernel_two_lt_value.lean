-- Prove2me | solution 1 for Auto.aux_C_meanFourScaleGaussianKernel_two_lt_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:48:09.408638+00:00
-- url     : https://prove2.me/submissions/9e43a7da-c7ed-416c-b850-be34207229e6

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_c2.hex_5e.Thm_Auto_aux_C_meanValueBumpEstimate_two
public import Theorems.hex_16.hex_65.Thm_Auto_constantGaussianBumpEstimate
public import Theorems.hex_b2.hex_cd.Thm_Auto_aux_C_secondGaussianEstimate_two_lt_value
public import Theorems.hex_6f.hex_08.Thm_Auto_constantSecondGaussianEstimate
public import Theorems.hex_00.hex_f4.Thm_Auto_aux_mean_maxUpTo_lt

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
    C_meanFourScaleGaussianKernel 2 < 20397963318112 := by
  have hM : aux_maxUpTo C_gaussianBumpEstimate 2 < 124 := by
    apply aux_mean_maxUpTo_lt
    intro n hn
    interval_cases n
    · exact (constantGaussianBumpEstimate 0).2.1.trans (by norm_num)
    · exact (constantGaussianBumpEstimate 0).2.2.1.trans (by norm_num)
    · exact (constantGaussianBumpEstimate 0).2.2.2.1
  have hS : aux_maxUpTo (fun n => (2 : ℝ) ^ n * C_secondGaussianEstimate n) 2 <
      4 * 159359088384 := by
    apply aux_mean_maxUpTo_lt
    intro n hn
    interval_cases n
    · calc
        (2 : ℝ) ^ 0 * C_secondGaussianEstimate 0 < (2 : ℝ) ^ 16 := by
          simpa using (constantSecondGaussianEstimate 0).2.1
        _ < 4 * 159359088384 := by norm_num
    · calc
        (2 : ℝ) ^ 1 * C_secondGaussianEstimate 1 = 2 * C_secondGaussianEstimate 1 := by
          norm_num
        _ < 2 * (2 : ℝ) ^ 22 :=
          mul_lt_mul_of_pos_left (constantSecondGaussianEstimate 0).2.2.1 (by norm_num)
        _ < 4 * 159359088384 := by norm_num
    · calc
        (2 : ℝ) ^ 2 * C_secondGaussianEstimate 2 = 4 * C_secondGaussianEstimate 2 := by
          norm_num
        _ < 4 * 159359088384 :=
          mul_lt_mul_of_pos_left aux_C_secondGaussianEstimate_two_lt_value (by norm_num)
  rw [C_meanFourScaleGaussianKernel, aux_C_meanValueBumpEstimate_two]
  have hfirst : 5 * 8 * aux_maxUpTo C_gaussianBumpEstimate 2 < 5 * 8 * 124 :=
    mul_lt_mul_of_pos_left hM (by norm_num)
  have hsecond : 4 * 8 * aux_maxUpTo (fun n => (2 : ℝ) ^ n * C_secondGaussianEstimate n) 2 <
      4 * 8 * (4 * 159359088384) := mul_lt_mul_of_pos_left hS (by norm_num)
  calc
    5 * 8 * aux_maxUpTo C_gaussianBumpEstimate 2 +
        4 * 8 * aux_maxUpTo (fun n => (2 : ℝ) ^ n * C_secondGaussianEstimate n) 2 <
        5 * 8 * 124 + 4 * 8 * (4 * 159359088384) := add_lt_add hfirst hsecond
    _ = 20397963318112 := by norm_num
end Auto
