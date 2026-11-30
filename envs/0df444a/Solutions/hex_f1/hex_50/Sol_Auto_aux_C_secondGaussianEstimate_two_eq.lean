-- Prove2me | solution 1 for Auto.aux_C_secondGaussianEstimate_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:21:28.790137+00:00
-- url     : https://prove2.me/submissions/6122a3fa-2b1d-4523-851e-43481fef6498

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_f4.hex_1e.Thm_Auto_aux_C_secondGaussianEstimate_eq_q_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution : C_secondGaussianEstimate 2 =
    8 * ((((2 * Real.pi)⁻¹) ^ 2 * C_gaussianBumpEstimate 0 * C_faaDiBruno 2) +
      (2 * (2 * Real.pi)⁻¹ * C_gaussianBumpEstimate 1 * C_faaDiBruno 1) +
      (C_gaussianBumpEstimate 2 * C_faaDiBruno 0)) := by
  rw [aux_C_secondGaussianEstimate_eq_q_sum]
  norm_num [Finset.sum_range_succ]
end Auto
