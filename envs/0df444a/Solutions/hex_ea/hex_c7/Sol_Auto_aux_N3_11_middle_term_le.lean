-- Prove2me | solution 1 for Auto.aux_N3_11_middle_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:12:53.722774+00:00
-- url     : https://prove2.me/submissions/095b15c6-3d12-4752-8bd1-1cc065865f9e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_52.hex_88.Thm_Auto_aux_C_derivativeEstimateForG_nonneg
public import Theorems.hex_db.hex_00.Thm_Auto_aux_N3_11_middle_prod_bound
public import Theorems.hex_c9.hex_ff.Thm_Auto_aux_C_derivativeEstimateForG_two_le_fiftyFour

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (x : Fin ((OrderedFinpartition.atomic 1).extendLeft).length) :
    C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle x).length *
        (∏ j, C_gaussianBumpDecay
          (((OrderedFinpartition.atomic 1).extendLeft.extendMiddle x).partSize j) 5) ≤
      459542937600 := by
  calc
    C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle x).length *
        (∏ j, C_gaussianBumpDecay
          (((OrderedFinpartition.atomic 1).extendLeft.extendMiddle x).partSize j) 5) ≤
        C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle x).length *
          (328320 * 25920) :=
      mul_le_mul_of_nonneg_left (aux_N3_11_middle_prod_bound x)
        (aux_C_derivativeEstimateForG_nonneg _)
    _ = C_derivativeEstimateForG 2 * (328320 * 25920) := by
      simp [OrderedFinpartition.extendMiddle_length, OrderedFinpartition.extendLeft_length,
        OrderedFinpartition.atomic_length]
    _ ≤ 54 * (328320 * 25920) :=
      mul_le_mul_of_nonneg_right aux_C_derivativeEstimateForG_two_le_fiftyFour (by norm_num)
    _ = 459542937600 := by norm_num
end Auto
