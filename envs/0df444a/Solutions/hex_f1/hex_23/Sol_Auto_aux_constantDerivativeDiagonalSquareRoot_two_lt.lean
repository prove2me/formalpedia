-- Prove2me | solution 1 for Auto.aux_constantDerivativeDiagonalSquareRoot_two_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:23.796646+00:00
-- url     : https://prove2.me/submissions/075b4bd6-297d-4da7-b1fe-8114bf3fbb94

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5a.hex_58.Thm_Auto_aux_constantDerivativeDiagonalSquareRoot_two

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
    C_derivativeDiagonalSquareRoot 2 < 2 ^ 16 := by
  rw [aux_constantDerivativeDiagonalSquareRoot_two]
  have hsqrt : Real.sqrt (19 : ℝ) < 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19),
      Real.sqrt_nonneg (19 : ℝ)]
  nlinarith
end Auto
