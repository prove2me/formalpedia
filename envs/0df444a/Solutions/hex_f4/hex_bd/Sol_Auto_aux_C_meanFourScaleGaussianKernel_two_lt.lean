-- Prove2me | solution 1 for Auto.aux_C_meanFourScaleGaussianKernel_two_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:54:22.209207+00:00
-- url     : https://prove2.me/submissions/b0ccd504-15df-46f8-a8a8-43ca23858ac6

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_da.hex_1e.Thm_Auto_aux_C_meanFourScaleGaussianKernel_two_lt_value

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
    C_meanFourScaleGaussianKernel 2 < (2 : ℝ) ^ 45 :=
  aux_C_meanFourScaleGaussianKernel_two_lt_value.trans (by norm_num)
end Auto
