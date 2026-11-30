-- Prove2me | solution 1 for Auto.aux_reduction_two_bump_seven_six
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:45:28.003185+00:00
-- url     : https://prove2.me/submissions/6a17912c-2ee8-4b32-a788-cddb8c3379b6

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_54.hex_e6.Thm_Auto_aux_reduction_two_bump_constant
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (x0 x1 t0 t1 : ℝ)
    (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t0 (x0 - p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (x1 - p)) ≤
      (2 : ℝ) ^ (6 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (x0 - x1) := by
  have hnonneg (p : ℝ) : 0 ≤
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (x0 - p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t1 (x1 - p) :=
    mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  have hraw : (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t0 (x0 - p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (x1 - p)) ≤
      C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) *
        scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (x0 - x1) := by
    rw [← abs_of_nonneg (integral_nonneg hnonneg)]
    by_cases h : t0 ≤ t1
    · have htwo := twoBumpEstimate x1 x0 t1 t0 (7 / 6 : ℝ) (7 / 6 : ℝ)
        ht1 ht0 h (by norm_num) (by norm_num)
      calc
        |∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t0 (x0 - p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (x1 - p)| =
            |∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) t1 (x1 - p) *
              scaledBracketBumpReal (7 / 6 : ℝ) t0 (x0 - p)| := by
              congr 1
              apply integral_congr_ae
              filter_upwards [] with p
              ring
        _ ≤ C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) *
            scaledBracketBumpReal (min (7 / 6 : ℝ) (7 / 6 : ℝ)) t1 (x1 - x0) := htwo
        _ = C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) *
            scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (x0 - x1) := by
              rw [min_self, max_eq_right h, show x1 - x0 = -(x0 - x1) by ring,
                aux_scaledBracketBumpReal_neg]
    · have h' : t1 ≤ t0 := le_of_not_ge h
      have htwo := twoBumpEstimate x0 x1 t0 t1 (7 / 6 : ℝ) (7 / 6 : ℝ)
        ht0 ht1 h' (by norm_num) (by norm_num)
      simpa [max_eq_left h'] using htwo
  have hmax : 0 < max t0 t1 := lt_of_lt_of_le ht0 (le_max_left _ _)
  have hB : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) (max t0 t1) (x0 - x1) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ hmax
  exact hraw.trans (mul_le_mul_of_nonneg_right aux_reduction_two_bump_constant.le hB)
end Auto
