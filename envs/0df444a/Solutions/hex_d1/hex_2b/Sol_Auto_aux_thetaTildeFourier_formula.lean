-- Prove2me | solution 1 for Auto.aux_thetaTildeFourier_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:59.256186+00:00
-- url     : https://prove2.me/submissions/d9a07db1-3d40-432d-baf9-3e547392bf75

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_d6.hex_b4.Thm_Auto_aux_thetaPrimitive_tilde_fourier_deriv

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    aux_phiThreeBC.C b = fun xi : ℝ =>
      (2 * Real.pi * Complex.I * (xi : ℂ)) * aux_thetaTildeFourier b xi := by
  funext xi
  simpa [aux_phiThreeBC.C, aux_thetaTildeFourier, smul_eq_mul] using
    congrFun (aux_thetaPrimitive_tilde_fourier_deriv b) xi
end Auto
