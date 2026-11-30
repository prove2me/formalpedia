-- Prove2me | solution 1 for Auto.aux_phiThree.factorA_deriv_three_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:10.822911+00:00
-- url     : https://prove2.me/submissions/4b63e686-7389-4437-b95c-9511bafdb4ee

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_dd.hex_06.Thm_Auto_aux_phiThree_norm_iteratedDeriv_factorA_le
public import Theorems.hex_e4.hex_14.Thm_Auto_aux_phiThree_factorA_scale_three_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (k : ℤ) (hk : (-2 : ℤ) ≤ k) (x : ℝ) :
    ‖iteratedDeriv 3 (factorA k) x‖ ≤ 2048 := by
  have hpi : 2 * Real.pi ≤ 8 := by nlinarith [Real.pi_le_four]
  have hpi3 : (2 * Real.pi) ^ (3 : ℕ) ≤ 512 := by
    calc
      (2 * Real.pi) ^ (3 : ℕ) ≤ (8 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hpi 3
      _ = 512 := by norm_num
  calc
    ‖iteratedDeriv 3 (factorA k) x‖ ≤
        (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (3 : ℕ) *
          ((2 * Real.pi) ^ (3 : ℕ) / ((3 : ℕ) + 1 : ℝ)) := by
      simpa only using norm_iteratedDeriv_factorA_le k 3 (by norm_num) x
    _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (3 : ℕ) *
          ((2 * Real.pi) ^ (3 : ℕ) / 4) := by norm_num
    _ ≤ 16 * ((2 * Real.pi) ^ (3 : ℕ) / 4) := by
      apply mul_le_mul_of_nonneg_right (factorA_scale_three_le k hk)
      positivity
    _ ≤ 16 * (512 / 4) := by
      apply mul_le_mul_of_nonneg_left
      · exact div_le_div_of_nonneg_right hpi3 (by norm_num)
      · norm_num
    _ = 16 * 512 / 4 := by ring
    _ = 2048 := by norm_num
end Auto.aux_phiThree
