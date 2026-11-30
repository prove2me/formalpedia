-- Prove2me | solution 1 for Auto.aux_phiThree.factorA_scale_three_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:50:46.055576+00:00
-- url     : https://prove2.me/submissions/49398ebe-aa15-4678-897e-b29be51b1c77

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_09.hex_20.Thm_Auto_aux_phiThree_factorA_scale_three

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (k : ℤ) (hk : (-2 : ℤ) ≤ k) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k)) ^ (3 : ℕ) ≤ 16 := by
  rw [factorA_scale_three]
  calc
    (2 : ℝ) ^ (-2 * k) ≤ (2 : ℝ) ^ (4 : ℤ) := by
      apply zpow_le_zpow_right₀ (by norm_num)
      omega
    _ = 16 := by norm_num
end Auto.aux_phiThree
