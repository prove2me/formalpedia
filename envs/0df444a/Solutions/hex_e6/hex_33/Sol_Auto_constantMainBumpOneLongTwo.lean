-- Prove2me | solution 1 for Auto.constantMainBumpOneLongTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:41.015077+00:00
-- url     : https://prove2.me/submissions/4349dcef-0536-482f-962a-42694f3130a4

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b1.hex_c4.Thm_Auto_constantNonWhitneySkipReduction


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_mainBumpOneLongTwo n < (8 / 9 : ℝ) * (2 : ℝ) ^ 543 := by
  unfold C_mainBumpOneLongTwo
  calc
    2 * C_inductPositiveTermsReductionNonWhitneySkip n <
        2 * ((8 / 9 : ℝ) * (2 : ℝ) ^ 542) :=
      mul_lt_mul_of_pos_left (constantNonWhitneySkipReduction hn) (by norm_num)
    _ = (8 / 9 : ℝ) * (2 : ℝ) ^ 543 := by
      calc
        2 * ((8 / 9 : ℝ) * (2 : ℝ) ^ 542) =
            (8 / 9 : ℝ) * ((2 : ℝ) ^ 1 * (2 : ℝ) ^ 542) := by
              set_option exponentiation.threshold 1000 in
                ring
        _ = (8 / 9 : ℝ) * (2 : ℝ) ^ (1 + 542) := by rw [← pow_add]
        _ = (8 / 9 : ℝ) * (2 : ℝ) ^ 543 := by norm_num
end Auto
