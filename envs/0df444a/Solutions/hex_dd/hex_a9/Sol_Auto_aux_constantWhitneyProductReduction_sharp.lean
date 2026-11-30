-- Prove2me | solution 1 for Auto.aux_constantWhitneyProductReduction_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:21:38.681886+00:00
-- url     : https://prove2.me/submissions/92588a0b-7190-4ec2-ae68-e22f5c441438

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_37.hex_c1.Thm_Auto_constantWhitneyGapReduction


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_inductPositiveTermsReductionWhitneyProduct n <
      (1397 / 2048 : ℝ) * (2 : ℝ) ^ 569 := by
  unfold C_inductPositiveTermsReductionWhitneyProduct
    C_inductPositiveTermsReductionWhitney
  calc
    (2 : ℝ) ^ 12 * (11 * C_inductPositiveTermsReductionWhitneyGap n) <
        (2 : ℝ) ^ 12 * (11 * ((127 / 128 : ℝ) * (2 : ℝ) ^ 553)) := by
      exact mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left (constantWhitneyGapReduction hn) (by norm_num))
        (by positivity)
    _ = (1397 / 2048 : ℝ) * (2 : ℝ) ^ 569 := by
      calc
        (2 : ℝ) ^ 12 * (11 * ((127 / 128 : ℝ) * (2 : ℝ) ^ 553)) =
            ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 16) * (2 : ℝ) ^ 553 := by
              rw [show (2 : ℝ) ^ 12 = 4096 by norm_num,
                show (2 : ℝ) ^ 16 = 65536 by norm_num]
              set_option exponentiation.threshold 1000 in
                ring
        _ = (1397 / 2048 : ℝ) * ((2 : ℝ) ^ 16 * (2 : ℝ) ^ 553) := by
          set_option exponentiation.threshold 1000 in
            ring
        _ = (1397 / 2048 : ℝ) * (2 : ℝ) ^ 569 := by rw [← pow_add]
end Auto
