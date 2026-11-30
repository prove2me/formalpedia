-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_two_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:24:48.435224+00:00
-- url     : https://prove2.me/submissions/34308452-56ed-4358-87f2-43ef43ecfe62

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6b.hex_23.Thm_Auto_aux_C_faaDiBruno_two_sum_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution : C_faaDiBruno 2 < 8852889600 := by
  rw [C_faaDiBruno, if_neg (by norm_num)]
  calc
    (2 : ℝ) ^ (2 + 1) *
        ∑ c : OrderedFinpartition 2,
          C_derivativeEstimateForG c.length *
            (∏ j, C_gaussianBumpDecay (c.partSize j) (2 + 2)) ≤
      8 * (54 * 3600 * 3600 + 9 * 45600) := by
        calc
          (2 : ℝ) ^ (2 + 1) *
              ∑ c : OrderedFinpartition 2,
                C_derivativeEstimateForG c.length *
                  (∏ j, C_gaussianBumpDecay (c.partSize j) (2 + 2)) =
            8 * ∑ c : OrderedFinpartition 2,
              C_derivativeEstimateForG c.length *
                (∏ j, C_gaussianBumpDecay (c.partSize j) 4) := by norm_num
          _ ≤ 8 * (54 * 3600 * 3600 + 9 * 45600) :=
            mul_le_mul_of_nonneg_left aux_C_faaDiBruno_two_sum_bound (by norm_num)
    _ = 5602003200 := by norm_num
    _ < 8852889600 := by norm_num
end Auto
