-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_convolution_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:03:28.262132+00:00
-- url     : https://prove2.me/submissions/ce97f565-0049-49ba-afd7-be28c612a912

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6b.hex_a6.Thm_Auto_aux_diagonalSquareRoot_rhoScale_hasDerivAt
public import Theorems.hex_6c.hex_7c.Thm_Auto_aux_derivativeDiagonalSquareRoot_hasDerivAt_integral_convolution_right
public import Theorems.hex_0f.hex_09.Thm_Auto_aux_derivativeDiagonalSquareRoot_rhoScale_abs_uniform
public import Theorems.hex_66.hex_ee.Thm_Auto_aux_derivativeDiagonalSquareRoot_rhoScale_deriv_uniform
public import Theorems.hex_33.hex_6c.Thm_Auto_aux_derivativeDiagonalSquareRoot_gaussianRescale_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (s r x : ℝ)
    (hs : 0 < s) (hr : 0 < r) :
    Integrable (fun y : ℝ => gaussianRescale s y *
      deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)) ∧
      HasDerivAt (fun z : ℝ => ∫ y : ℝ, gaussianRescale s y *
        aux_diagonalSquareRoot_rhoScale r (z - y))
        (∫ y : ℝ, gaussianRescale s y *
          deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)) x := by
  have hdiff : Differentiable ℝ (aux_diagonalSquareRoot_rhoScale r) :=
    fun z => (aux_diagonalSquareRoot_rhoScale_hasDerivAt r z hr).differentiableAt
  have hderiv (z : ℝ) : HasDerivAt (aux_diagonalSquareRoot_rhoScale r)
      (deriv (aux_diagonalSquareRoot_rhoScale r) z) z := by
    rw [(aux_diagonalSquareRoot_rhoScale_hasDerivAt r z hr).deriv]
    exact aux_diagonalSquareRoot_rhoScale_hasDerivAt r z hr
  exact aux_derivativeDiagonalSquareRoot_hasDerivAt_integral_convolution_right
    (gaussianRescale s) (aux_diagonalSquareRoot_rhoScale r) x
    (C_squareRootGaussianDecay * r⁻¹)
    (C_gaussianBumpDecay 1 2 * r⁻¹ * r⁻¹)
    (aux_derivativeDiagonalSquareRoot_gaussianRescale_integrable hs) hdiff.continuous
    (fun z => aux_derivativeDiagonalSquareRoot_rhoScale_abs_uniform (x := z) hr)
    hderiv
    (fun z => aux_derivativeDiagonalSquareRoot_rhoScale_deriv_uniform (x := z) hr)
end Auto
