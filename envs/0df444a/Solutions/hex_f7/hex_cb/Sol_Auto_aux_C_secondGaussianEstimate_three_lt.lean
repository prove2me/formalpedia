-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_three_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:37:51.209682+00:00
-- url     : https://prove2.me/submissions/442e7b42-ca52-4443-b40e-836abb4a313b

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_52.hex_82.Thm_Auto_aux_C_secondGaussianEstimate_three_lt_value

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
    C_secondGaussianEstimate 3 < (2 : ℝ) ^ 60 := by
  calc
    C_secondGaussianEstimate 3 < 767070519557262336 := aux_C_secondGaussianEstimate_three_lt_value
    _ < (2 : ℝ) ^ 60 := by norm_num
end Auto
