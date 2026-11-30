-- Prove2me | solution 1 for Auto.constantNonWhitneyReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:11:55.11613+00:00
-- url     : https://prove2.me/submissions/4017e56c-c5df-4aa3-9e46-96fe9b06df43

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_73.hex_c8.Thm_Auto_constantDiagonalBandReduction
public import Theorems.hex_84.hex_2b.Thm_Auto_constantOneScaleWindow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
set_option exponentiation.threshold 600
namespace Auto
theorem _root_.solution :
    C_inductPositiveTermsReductionNonWhitney <
      (8 / 9 : ℝ) * (2 : ℝ) ^ 541 := by
  have hratio : C_uniPair / (2 * Real.pi) < (2 : ℝ) ^ 15 / 6 := by
    rw [C_uniPair]
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith [Real.pi_gt_three]
  have hratio_nonneg : 0 ≤ C_uniPair / (2 * Real.pi) := by
    rw [C_uniPair]
    positivity
  have hratio_four : (C_uniPair / (2 * Real.pi)) ^ 4 <
      ((2 : ℝ) ^ 15 / 6) ^ 4 := by
    exact pow_lt_pow_left₀ hratio hratio_nonneg (by norm_num)
  have hright_one : (1 : ℝ) ≤ ((2 : ℝ) ^ 15 / 6) ^ 4 := by norm_num
  have hmax : max 1 ((C_uniPair / (2 * Real.pi)) ^ 4) ≤
      ((2 : ℝ) ^ 15 / 6) ^ 4 := by
    exact max_le hright_one hratio_four.le
  have hfirst : C_oneScaleEstimateWindow <
      (1 / 9 : ℝ) * (2 : ℝ) ^ 541 := by
    rw [constantOneScaleWindow]
    have hfactor : (1 : ℝ) < (1 / 9 : ℝ) * (2 : ℝ) ^ 61 := by norm_num
    calc
      (2 : ℝ) ^ 39 < (2 : ℝ) ^ 480 :=
        pow_lt_pow_right₀ (by norm_num) (by norm_num)
      _ = 1 * (2 : ℝ) ^ 480 := by ring
      _ < ((1 / 9 : ℝ) * (2 : ℝ) ^ 61) * (2 : ℝ) ^ 480 :=
        mul_lt_mul_of_pos_right hfactor (by positivity)
      _ = (1 / 9 : ℝ) * ((2 : ℝ) ^ 61 * (2 : ℝ) ^ 480) := by ring
      _ = (1 / 9 : ℝ) * (2 : ℝ) ^ 541 := by rw [← pow_add]
  have hsecond :
      128 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 4) * C_smoothDecay2 2 ^ 2 *
          C_diagonalBandReduction <
        (7 / 9 : ℝ) * (2 : ℝ) ^ 541 := by
    by_cases hdiag : 0 ≤ C_diagonalBandReduction
    · calc
        128 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 4) * C_smoothDecay2 2 ^ 2 *
            C_diagonalBandReduction ≤
            (128 * ((2 : ℝ) ^ 15 / 6) ^ 4 * C_smoothDecay2 2 ^ 2) *
              C_diagonalBandReduction := by gcongr
        _ < (128 * ((2 : ℝ) ^ 15 / 6) ^ 4 * C_smoothDecay2 2 ^ 2) *
            ((63 / 64 : ℝ) * (2 : ℝ) ^ 480) := by
              apply mul_lt_mul_of_pos_left constantDiagonalBandReduction
              norm_num [C_smoothDecay2]
        _ = (7 / 9 : ℝ) * (2 : ℝ) ^ 541 := by
              have hcoeff :
                  (128 : ℝ) * (((2 : ℝ) ^ 15 / 6) ^ 4) * C_smoothDecay2 2 ^ 2 *
                      (63 / 64 : ℝ) =
                    (7 / 9 : ℝ) * (2 : ℝ) ^ 61 := by
                  norm_num [C_smoothDecay2]
              calc
                (128 * ((2 : ℝ) ^ 15 / 6) ^ 4 * C_smoothDecay2 2 ^ 2) *
                    ((63 / 64 : ℝ) * (2 : ℝ) ^ 480) =
                    ((128 : ℝ) * (((2 : ℝ) ^ 15 / 6) ^ 4) * C_smoothDecay2 2 ^ 2 *
                      (63 / 64 : ℝ)) * (2 : ℝ) ^ 480 := by ring
                _ = ((7 / 9 : ℝ) * (2 : ℝ) ^ 61) * (2 : ℝ) ^ 480 := by rw [hcoeff]
                _ = (7 / 9 : ℝ) * ((2 : ℝ) ^ 61 * (2 : ℝ) ^ 480) := by ring
                _ = (7 / 9 : ℝ) * (2 : ℝ) ^ 541 := by rw [← pow_add]
    · have hprefix_nonneg :
          0 ≤ 128 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 4) * C_smoothDecay2 2 ^ 2 := by
          positivity
      have hnonpos :
          128 * max 1 ((C_uniPair / (2 * Real.pi)) ^ 4) * C_smoothDecay2 2 ^ 2 *
              C_diagonalBandReduction ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hprefix_nonneg (le_of_not_ge hdiag)
      exact hnonpos.trans_lt (by positivity)
  unfold C_inductPositiveTermsReductionNonWhitney
  linarith
end Auto
