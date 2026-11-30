-- Prove2me | solution 1 for Auto.constantLeftBumpOneShortOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:40:13.216811+00:00
-- url     : https://prove2.me/submissions/f14ce46f-e743-4de0-b9a7-f059be111636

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
    C_leftBumpOneShortOne n <
      (185801 / 262144 : ℝ) * (2 : ℝ) ^ 628 := by
  have hWhitney : C_inductPositiveTermsReductionWhitney n <
      (1397 / 2048 : ℝ) * (2 : ℝ) ^ 557 := by
    unfold C_inductPositiveTermsReductionWhitney
    calc
      11 * C_inductPositiveTermsReductionWhitneyGap n <
          11 * ((127 / 128 : ℝ) * (2 : ℝ) ^ 553) :=
        mul_lt_mul_of_pos_left (constantWhitneyGapReduction hn) (by norm_num)
      _ = (1397 / 2048 : ℝ) * ((2 : ℝ) ^ 4 * (2 : ℝ) ^ 553) := by
        norm_num
        set_option exponentiation.threshold 1000 in
          ring
      _ = (1397 / 2048 : ℝ) * (2 : ℝ) ^ 557 := by
        rw [← pow_add]
  have hA : 0 < (2 : ℝ) ^ 2 * C_thetaPrimitive 2 ^ 2 * C_thetaTOffcenter := by
    norm_num [C_thetaPrimitive, C_uniPair, C_thetaTOffcenter]
  unfold C_leftBumpOneShortOne
  calc
    (2 : ℝ) ^ 2 * C_inductPositiveTermsReductionWhitney n * C_thetaPrimitive 2 ^ 2 *
        C_thetaTOffcenter =
        ((2 : ℝ) ^ 2 * C_thetaPrimitive 2 ^ 2 * C_thetaTOffcenter) *
          C_inductPositiveTermsReductionWhitney n := by ring
    _ < ((2 : ℝ) ^ 2 * C_thetaPrimitive 2 ^ 2 * C_thetaTOffcenter) *
        ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 557) :=
      mul_lt_mul_of_pos_left hWhitney hA
    _ = (185801 / 262144 : ℝ) * ((2 : ℝ) ^ 71 * (2 : ℝ) ^ 557) := by
      norm_num [C_thetaPrimitive, C_uniPair, C_thetaTOffcenter]
      set_option exponentiation.threshold 1000 in
        ring
    _ = (185801 / 262144 : ℝ) * (2 : ℝ) ^ 628 := by
      rw [← pow_add]
end Auto
