-- Prove2me | solution 1 for Auto.aux_N3_two_one_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:08:27.453128+00:00
-- url     : https://prove2.me/submissions/aeb94188-cdc9-4f23-a686-88585f805537

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_ff.hex_10.Thm_Auto_aux_C_gaussianBumpDecay_one_five_le
public import Theorems.hex_3f.hex_31.Thm_Auto_aux_C_gaussianBumpDecay_two_five_le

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
    C_gaussianBumpDecay 2 5 * C_gaussianBumpDecay 1 5 ≤ 328320 * 25920 := by
  exact mul_le_mul aux_C_gaussianBumpDecay_two_five_le
    aux_C_gaussianBumpDecay_one_five_le
    (aux_C_gaussianBumpDecay_nonneg 1 5) (by norm_num)
end Auto
