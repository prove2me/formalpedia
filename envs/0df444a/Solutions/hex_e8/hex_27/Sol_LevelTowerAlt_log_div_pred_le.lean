-- Prove2me | solution 1 for LevelTowerAlt.log_div_pred_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:45:34.470034+00:00
-- url     : https://prove2.me/submissions/4c6ab010-7b88-437b-8fd4-f0ca0cb3fdd6

import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPrimeLogDivPredLeLogAdd
import Definitions.hex_de.hex_f9.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SumLogPrimeRatioLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution (p B : ℕ) (hB : 2 ≤ B) (h : B < p) :
    Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 3 * Real.log B / B := by
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (B : ℝ) + 1 ≤ p := by exact_mod_cast h
  have hB0 : (0 : ℝ) < B := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlogB : 0.6931471803 < Real.log B :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hB2)
  have hratio : Real.log ((p : ℝ) / B) ≤ (p : ℝ) / B - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp0 hB0)
  rw [Real.log_div hp0.ne' hB0.ne'] at hratio
  have key : Real.log p * B ≤ B * Real.log B + ((p : ℝ) - B) := by
    have h1 := mul_le_mul_of_nonneg_right hratio hB0.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hB0.ne', one_mul] at h1
    linarith
  rw [div_le_div_iff₀ hp1 hB0]
  have h3 : 0 ≤ 3 * ((p : ℝ) - 1) - B := by linarith
  have h4 := mul_le_mul_of_nonneg_right hlogB.le h3
  nlinarith
end LevelTowerAlt
