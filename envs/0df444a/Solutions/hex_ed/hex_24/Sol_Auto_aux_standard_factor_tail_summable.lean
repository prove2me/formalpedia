-- Prove2me | solution 1 for Auto.aux_standard_factor_tail_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:14:11.482455+00:00
-- url     : https://prove2.me/submissions/7509cff9-73ca-46ab-801f-dee674e01fe5

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (R : ℝ) :
    Summable (fun i : ℕ => ((Real.pi / 4) * R) ^ 2 * ((1 / 4 : ℝ) ^ i)) := by
  exact (summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _
end Auto
