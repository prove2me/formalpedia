-- Prove2me | solution 1 for Auto.aux_standardBumpRadiusSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:14:27.202247+00:00
-- url     : https://prove2.me/submissions/4dbd6bbe-ddbd-49fa-be77-85bdfbdcbe4d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_61.hex_c3.Thm_Auto_aux_standardBumpRadius_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) : 0 ≤ aux_standardBumpRadiusSum n := by
  exact Finset.sum_nonneg fun i _ => aux_standardBumpRadius_nonneg i
end Auto
