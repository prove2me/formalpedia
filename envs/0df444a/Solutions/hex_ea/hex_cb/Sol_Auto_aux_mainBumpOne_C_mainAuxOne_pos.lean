-- Prove2me | solution 1 for Auto.aux_mainBumpOne_C_mainAuxOne_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:14.139469+00:00
-- url     : https://prove2.me/submissions/db3d360f-c94b-4aee-b7ca-f1ea846385ce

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
theorem _root_.solution (n : ℕ) : 0 < C_mainAuxOne n := by
  have hdiagonal : 0 ≤ C_diagonalBandReduction := by
    unfold C_diagonalBandReduction
    exact add_nonneg
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) aux_CincreaseDataReduction_nonneg)
  have hnonWhitney : 0 < C_inductPositiveTermsReductionNonWhitney := by
    unfold C_inductPositiveTermsReductionNonWhitney
    apply add_pos_of_pos_of_nonneg
    · norm_num [C_oneScaleEstimateWindow, C_uniPair]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (by positivity)) hdiagonal
  have hskip : 0 < C_inductPositiveTermsReductionNonWhitneySkip n := by
    unfold C_inductPositiveTermsReductionNonWhitneySkip
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hnonWhitney
  have hgap : 0 < C_inductPositiveTermsReductionWhitneyGap n := by
    unfold C_inductPositiveTermsReductionWhitneyGap
    apply add_pos_of_pos_of_nonneg
    · exact mul_pos (by norm_num) hskip
    · exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
        (sq_nonneg _))) hdiagonal
  have hWhitney : 0 < C_inductPositiveTermsReductionWhitney n := by
    unfold C_inductPositiveTermsReductionWhitney
    exact mul_pos (by norm_num) hgap
  have hproduct : 0 < C_inductPositiveTermsReductionWhitneyProduct n := by
    unfold C_inductPositiveTermsReductionWhitneyProduct
    exact mul_pos (by positivity) hWhitney
  unfold C_mainAuxOne
  exact mul_pos (by positivity) hproduct
end Auto
