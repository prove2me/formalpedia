-- Prove2me | solution 1 for Auto.aux_constantDiagonalSquareRoot_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:15:56.886184+00:00
-- url     : https://prove2.me/submissions/597379e5-a43e-428d-b7e4-d73908200413

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_22.hex_40.Thm_Auto_aux_twoBumpEstimate_two_two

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
    C_diagonalSquareRoot 2 = 51 * 2 ^ 6 * Real.sqrt 2 := by
  rw [C_diagonalSquareRoot, C_squareRootGaussianDecay,
    aux_twoBumpEstimate_two_two]
  norm_num [C_gaussianBumpDecay, Real.rpow_natCast, Real.sqrt_eq_rpow]
  ring
end Auto
