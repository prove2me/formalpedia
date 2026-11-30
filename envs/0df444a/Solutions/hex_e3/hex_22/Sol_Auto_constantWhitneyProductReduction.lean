-- Prove2me | solution 1 for Auto.constantWhitneyProductReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:27:47.002723+00:00
-- url     : https://prove2.me/submissions/3413a55f-fff8-4cc6-8a1f-5d8362693089

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_41.hex_c8.Thm_Auto_constantWhitneyReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_inductPositiveTermsReductionWhitneyProduct n < (2 : ℝ) ^ 569 := by
  unfold C_inductPositiveTermsReductionWhitneyProduct
  calc
    (2 : ℝ) ^ 12 * C_inductPositiveTermsReductionWhitney n <
        (2 : ℝ) ^ 12 * (2 : ℝ) ^ 557 :=
      mul_lt_mul_of_pos_left (constantWhitneyReduction hn) (by positivity)
    _ = (2 : ℝ) ^ (12 + 557) := by rw [← pow_add]
    _ = (2 : ℝ) ^ 569 := by norm_num
end Auto
