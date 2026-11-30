-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_polynomial_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:41:58.512866+00:00
-- url     : https://prove2.me/submissions/ee6f2967-063d-4a34-8550-da04e08dcb3c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6d.hex_74.Thm_Auto_aux_gaussianEstimate_polynomial_deriv
public import Theorems.hex_57.hex_3e.Thm_Auto_aux_gaussianEstimate_polynomial_odd_recurrence
public import Theorems.hex_58.hex_92.Thm_Auto_aux_gaussianEstimate_polynomial_even_recurrence

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) :
    aux_gaussianEstimate_polynomial (n + 1) x =
      deriv (aux_gaussianEstimate_polynomial n) x +
        2 * Real.pi * x * aux_gaussianEstimate_polynomial n x := by
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · exact aux_gaussianEstimate_polynomial_odd_recurrence q x
  · rw [show 2 * q + 1 + 1 = 2 * q + 2 by omega,
      aux_gaussianEstimate_polynomial_even_recurrence,
      aux_gaussianEstimate_polynomial_deriv]
    rw [show (2 * q + 1) / 2 + 1 = q + 1 by omega]
    ring
end Auto
