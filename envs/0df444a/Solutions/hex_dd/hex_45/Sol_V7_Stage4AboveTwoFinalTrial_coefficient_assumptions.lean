-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.coefficient_assumptions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:13:55.961553+00:00
-- url     : https://prove2.me/submissions/1b8b4b4b-1a5b-40f5-8a50-2a99e11c12b8

import Definitions.hex_a5.hex_b2.Def_V7_Proofs_Stage4AboveTwoDualPhase_AnalyticPrefix
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_11.hex_4f.Thm_V7_Stage4AboveTwoFinalTrial_increment_of_lt
import Theorems.hex_c6.hex_70.Thm_V7_Stage4AboveTwoFinalTrial_increment_at
import Theorems.hex_2e.hex_03.Thm_V7_Stage4AboveTwoFinalTrial_gamma_pos
import Theorems.hex_09.hex_e5.Thm_V7_Stage4AboveTwoFinalTrial_weight_pos
import Theorems.hex_d6.hex_77.Thm_V7_Stage4AboveTwoFinalTrial_weight_succ_relation
import Theorems.hex_58.hex_ab.Thm_V7_Stage4AboveTwoFinalTrial_alpha_row
import Theorems.hex_5e.hex_23.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_zero
import Theorems.hex_39.hex_77.Thm_V7_Stage4AboveTwoFinalTrial_coeffB_zero
import Theorems.hex_b8.hex_eb.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_support
import Theorems.hex_6f.hex_20.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_row_sum
import Theorems.hex_07.hex_fc.Thm_V7_Stage4AboveTwoFinalTrial_coeffB_row_sum
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_3c.hex_36.Thm_V7_Stage3BelowTwoS3F_coeffB_row_sum
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_36.hex_b9.Thm_V7_Stage3BelowTwoS3F_coeffC_row_sum
import Theorems.hex_8b.hex_78.Thm_V7_Stage3BelowTwoS3F_coeffC_support
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_8d.hex_db.Thm_V7_Stage3BelowTwoS3F_weight_pos
import Theorems.hex_eb.hex_9e.Thm_V7_Stage3BelowTwoS3F_weight_succ_relation
import Theorems.hex_0f.hex_4f.Thm_V7_Stage4AboveTwo_gamma_pos
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt


attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.alpha_row
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffC_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffB_zero

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eta : ℝ) (n : ℕ) (hp : 2 < p)
    (heta : 0 < eta) (hn : 1 ≤ n) :
    AboveCoefficientAssumptions n (weight p eta n) (increment p eta n)
      (alpha p eta n) (coeffC p eta n) (coeffB p eta n) := by
  refine ⟨?_, ?_, increment_at hn, coeffC_zero, coeffB_zero, ?_, ?_, ?_, ?_, ?_⟩
  · exact weight_pos hp heta hn (by omega)
  · rw [weight_at, weight_of_lt (show n - 1 < n by omega)]
    have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      push_cast
      ring
    rw [hcast]
  · intro k hk
    refine ⟨weight_pos hp heta hn (by omega), ?_, increment_of_lt hk,
      fun i => alpha_row hk⟩
    rw [weight_succ_relation hp heta hn hk]
    have hinc : 0 ≤ increment p eta n (k + 1) := by
      by_cases hsucc : k + 1 < n
      · rw [increment_of_lt hsucc]
        simp only [show k + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
        rw [weight_of_lt hsucc, weight_of_lt hk]
        have hg : 0 < aboveGamma p eta n := gamma_pos hp heta hn
        push_cast
        rw [show aboveGamma p eta n * ((k : ℝ) + 1 + 1) ^ 2 -
            aboveGamma p eta n * ((k : ℝ) + 1) ^ 2 =
            aboveGamma p eta n * (2 * (k : ℝ) + 3) by ring]
        positivity
      · have heq : k + 1 = n := by omega
        rw [heq, increment_at hn]
    linarith
  · intro k hk i
    exact ⟨rfl, rfl⟩
  · exact coeffC_row_sum p eta n hp heta hn
  · intro k hk i hi
    exact coeffC_support p eta n k i hi
  · exact coeffB_row_sum p eta n hp heta hn
end V7.Stage4AboveTwoFinalTrial
