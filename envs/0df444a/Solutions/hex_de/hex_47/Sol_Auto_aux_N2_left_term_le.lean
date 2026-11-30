-- Prove2me | solution 1 for Auto.aux_N2_left_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:10:37.250614+00:00
-- url     : https://prove2.me/submissions/b6c224cf-a69f-4d83-b31e-ab74577a8242

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_3f.hex_6c.Thm_Auto_aux_C_derivativeEstimateForG_le
public import Theorems.hex_3a.hex_76.Thm_Auto_aux_atomicOne_extendLeft_prod
public import Theorems.hex_0c.hex_ba.Thm_Auto_aux_C_gaussianBumpDecay_one_four_le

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
    C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft).length *
        ∏ j, C_gaussianBumpDecay
          ((OrderedFinpartition.atomic 1).extendLeft.partSize j) 4 ≤
      54 * 3600 * 3600 := by
  have hderiv : C_derivativeEstimateForG 2 ≤ 54 := by
    calc
      C_derivativeEstimateForG 2 ≤ ((2 : ℕ).factorial : ℝ) * (3 : ℝ) ^ (2 + 1) :=
        aux_C_derivativeEstimateForG_le 2
      _ = 54 := by norm_num
  have hterm_eq :
      C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft).length *
          ∏ j, C_gaussianBumpDecay
            ((OrderedFinpartition.atomic 1).extendLeft.partSize j) 4 =
        C_derivativeEstimateForG 2 *
          (C_gaussianBumpDecay 1 4 * C_gaussianBumpDecay 1 4) := by
    rw [aux_atomicOne_extendLeft_prod]
    simp [OrderedFinpartition.extendLeft_length, OrderedFinpartition.atomic_length]
  rw [hterm_eq]
  calc
    C_derivativeEstimateForG 2 *
        (C_gaussianBumpDecay 1 4 * C_gaussianBumpDecay 1 4) ≤
      54 * (3600 * 3600) := by
        apply mul_le_mul
        · exact hderiv
        · exact mul_le_mul aux_C_gaussianBumpDecay_one_four_le
            aux_C_gaussianBumpDecay_one_four_le
            (aux_C_gaussianBumpDecay_nonneg 1 4) (by norm_num)
        · exact mul_nonneg (aux_C_gaussianBumpDecay_nonneg 1 4)
            (aux_C_gaussianBumpDecay_nonneg 1 4)
        · positivity
    _ = 54 * 3600 * 3600 := by ring
end Auto
