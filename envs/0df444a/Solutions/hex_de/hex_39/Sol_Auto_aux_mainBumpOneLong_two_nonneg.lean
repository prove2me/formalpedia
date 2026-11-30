-- Prove2me | solution 1 for Auto.aux_mainBumpOneLong_two_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:13.416478+00:00
-- url     : https://prove2.me/submissions/7ca82fb0-23d4-44ed-9d92-63226c039e90

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b2.hex_d9.Thm_Auto_aux_CincreaseDataReduction_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    0 ≤ C_mainBumpOneLongTwo n := by
  have hdiagonal : 0 ≤ C_diagonalBandReduction := by
    unfold C_diagonalBandReduction
    exact add_nonneg
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) aux_CincreaseDataReduction_nonneg)
  have hnonWhitney : 0 ≤ C_inductPositiveTermsReductionNonWhitney := by
    unfold C_inductPositiveTermsReductionNonWhitney
    apply add_nonneg
    · norm_num [C_oneScaleEstimateWindow, C_uniPair]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (by positivity)) hdiagonal
  have hskip : 0 ≤ C_inductPositiveTermsReductionNonWhitneySkip n := by
    unfold C_inductPositiveTermsReductionNonWhitneySkip
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) hnonWhitney
  unfold C_mainBumpOneLongTwo
  exact mul_nonneg (by norm_num) hskip
end Auto
