-- Prove2me | solution 1 for Auto.aux_C_derivativeEstimateForG_two_le_fiftyFour
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:09:59.069731+00:00
-- url     : https://prove2.me/submissions/fdb96229-c78d-406a-a30c-2b4687aaa9df

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3f.hex_6c.Thm_Auto_aux_C_derivativeEstimateForG_le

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
    C_derivativeEstimateForG 2 ≤ 54 := by
  calc
    C_derivativeEstimateForG 2 ≤ ((2 : ℕ).factorial : ℝ) * (3 : ℝ) ^ (2 + 1) :=
      aux_C_derivativeEstimateForG_le 2
    _ = 54 := by norm_num
end Auto
