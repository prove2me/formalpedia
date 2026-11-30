-- Prove2me | solution 1 for Auto.aux_N3_11_middle_prod_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:08:10.602246+00:00
-- url     : https://prove2.me/submissions/ca7d4b7e-0bba-405c-b851-9b81b0254832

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
theorem _root_.solution
    (x : Fin ((OrderedFinpartition.atomic 1).extendLeft).length) :
    (∏ j, C_gaussianBumpDecay
      (((OrderedFinpartition.atomic 1).extendLeft.extendMiddle x).partSize j) 5) ≤
      328320 * 25920 := by
  change Fin 2 at x
  fin_cases x
  · change (∏ j : Fin 2, C_gaussianBumpDecay
      (Function.update
        (Fin.cons (α := fun _ : Fin 2 => ℕ) 1 (fun _ : Fin 1 => 1))
        0 (1 + 1) j) 5) ≤ 328320 * 25920
    rw [Fin.prod_univ_two]
    change C_gaussianBumpDecay 2 5 * C_gaussianBumpDecay 1 5 ≤ 328320 * 25920
    exact mul_le_mul aux_C_gaussianBumpDecay_two_five_le
      aux_C_gaussianBumpDecay_one_five_le
      (aux_C_gaussianBumpDecay_nonneg 1 5) (by norm_num)
  · change (∏ j : Fin 2, C_gaussianBumpDecay
      (Function.update
        (Fin.cons (α := fun _ : Fin 2 => ℕ) 1 (fun _ : Fin 1 => 1))
        1 (1 + 1) j) 5) ≤ 328320 * 25920
    rw [Fin.prod_univ_two]
    change C_gaussianBumpDecay 1 5 * C_gaussianBumpDecay 2 5 ≤ 328320 * 25920
    simpa [mul_comm] using
      (mul_le_mul aux_C_gaussianBumpDecay_two_five_le
        aux_C_gaussianBumpDecay_one_five_le
        (aux_C_gaussianBumpDecay_nonneg 1 5) (by norm_num))
end Auto
