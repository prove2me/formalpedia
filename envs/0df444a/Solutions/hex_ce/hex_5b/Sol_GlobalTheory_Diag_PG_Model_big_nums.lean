-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Model.big_nums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:20:45.284605+00:00
-- url     : https://prove2.me/submissions/e92ec08d-af82-4837-b961-45dda473bd2a

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Theorems.hex_72.hex_38.Thm_GlobalTheory_Diag_PG_Model_charpoly_eq_of_isIso
import Theorems.hex_2e.hex_82.Thm_GlobalTheory_Diag_PG_Model_twoPow_pos
import Theorems.hex_38.hex_c9.Thm_GlobalTheory_Diag_PG_Model_twoPow_mul_twoPow
import Theorems.hex_be.hex_73.Thm_GlobalTheory_Diag_PG_Model_twoPow_pow
import Theorems.hex_88.hex_ba.Thm_GlobalTheory_Diag_PG_Model_P_le
import Theorems.hex_ba.hex_d1.Thm_GlobalTheory_Diag_PG_Model_twoPow_rpow_of_mul_eq
import Theorems.hex_33.hex_c5.Thm_GlobalTheory_Diag_PG_Model_twoPow_rpow_le
import Theorems.hex_cb.hex_e9.Thm_GlobalTheory_Diag_PG_Model_twoPow_le_rpow
import Theorems.hex_99.hex_b0.Thm_GlobalTheory_Diag_PG_Model_twoPow_le_exp
import Theorems.hex_62.hex_e7.Thm_GlobalTheory_Diag_PG_Model_log_le_of_le_P
import Theorems.hex_20.hex_de.Thm_GlobalTheory_Diag_PG_Model_one_le_P
import Theorems.hex_b8.hex_29.Thm_GlobalTheory_Diag_PG_Wit_P_le
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_Diag_PG_Wit_charpoly_eq_of_isIso
import Theorems.hex_9c.hex_ef.Thm_GlobalTheory_Diag_PG_Wit_log_le_of_le_P
import Theorems.hex_e8.hex_96.Thm_GlobalTheory_Diag_PG_Wit_one_le_P
import Theorems.hex_d9.hex_f3.Thm_GlobalTheory_Diag_PG_Wit_twoPow_le_exp
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_Diag_PG_Wit_twoPow_le_rpow
import Theorems.hex_41.hex_82.Thm_GlobalTheory_Diag_PG_Wit_twoPow_mul_twoPow
import Theorems.hex_34.hex_61.Thm_GlobalTheory_Diag_PG_Wit_twoPow_pos
import Theorems.hex_5c.hex_29.Thm_GlobalTheory_Diag_PG_Wit_twoPow_pow
import Theorems.hex_29.hex_94.Thm_GlobalTheory_Diag_PG_Wit_twoPow_rpow_le
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_Diag_PG_Wit_twoPow_rpow_of_mul_eq
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Model
theorem _root_.solution (R : Ranks) (Del h : ℕ) (hm : (R.m : ℝ) = P 119925) (hf : (R.f : ℝ) = P 489601) (hk : (R.k : ℝ) = P 1092000)
    (ht : R.t = 4 * R.k + 1) (hD : (Del : ℝ) = P 32000000) (hh : (h : ℝ) = P 24000000) :
    Num R (P 240000) (1 / 200) Del h ∧
    (∀ lrd, Real.log 2 ≤ lrd → lrd ≤ P 600 → RankNums (P 240000) (1 / 200) 20 R.m R.f R.k lrd Del) ∧
    P 240000 ^ ((1 : ℝ) / 200 / 100) * (R.r : ℝ) ^ 19 * (R.f : ℝ) ^ 5 * P 240000 ^ ((1 : ℝ) / 200) ≤ 2 * h := by
  have L : P 240000 ^ ((1 : ℝ) / 200) = P 1200 := twoPow_rpow_of_mul_eq (by norm_num)
  have L2 : P 240000 ^ ((1 : ℝ) / 200 / 2) = P 600 := twoPow_rpow_of_mul_eq (by norm_num)
  have L3 : P 240000 ^ ((1 : ℝ) / 200 / 3) = P 400 := twoPow_rpow_of_mul_eq (by norm_num)
  have L4 : P 240000 ^ ((1 : ℝ) / 200 / 4) = P 300 := twoPow_rpow_of_mul_eq (by norm_num)
  have locP_mono₂ : P 240000 ^ ((1 : ℝ) / 200 / 100) = P 12 := twoPow_rpow_of_mul_eq (by norm_num)
  have q1 : (2 : ℝ) = P 1 := by rw [charpoly_eq_of_isIso]; norm_num
  have q2 : (4 : ℝ) = P 2 := by rw [charpoly_eq_of_isIso]; norm_num
  have hh2 : P 1200 / 2 = P 1199 := by
    rw [div_eq_iff (by norm_num), q1, twoPow_mul_twoPow]
  have big : ∀ n, 27 ≤ n → (100000000 : ℝ) ≤ P n := fun n hn => le_trans (by rw [charpoly_eq_of_isIso]; norm_num) (P_le hn)
  have ex : ∀ a n : ℕ, 27 ≤ n → a ≤ 100000000 → P a ≤ Real.exp (P n) := fun a n hn ha =>
    twoPow_le_exp (le_trans (by exact_mod_cast ha) (big n hn))
  have lg : ∀ a n : ℕ, 27 ≤ n → a ≤ 100000000 → Real.log (P a) ≤ P n := fun a n hn ha =>
    (log_le_of_le_P (twoPow_pos a) le_rfl).trans (le_trans (by exact_mod_cast ha) (big n hn))
  refine ⟨⟨?_, ?_, one_le_P _, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun lrd l1 l2 => ⟨?_, ?_, ?_, ?_, ?_, l1, ?_, ?_, ?_⟩, ?_⟩
  · have := one_le_P 32000000
    rw [← hD] at this; exact_mod_cast this
  · have h1 : 4 * (R.k : ℝ) ≤ h := by rw [hk, hh, q2, twoPow_mul_twoPow]; exact P_le (by norm_num)
    have h2 : 4 * R.k ≤ h := by exact_mod_cast h1
    have := R.m_add_three_le_k
    omega
  · rw [L, L3, hh2]; exact P_le (by norm_num)
  · rw [bx, L, twoPow_rpow_of_mul_eq (n := 1320000) (by norm_num), q2, twoPow_mul_twoPow]; exact ex _ _ (by norm_num) (by norm_num)
  · rw [L, hh2, hk, q1, twoPow_mul_twoPow, twoPow_mul_twoPow]; exact ex _ _ (by norm_num) (by norm_num)
  · rw [L, hh2, hm, hh, q1, twoPow_mul_twoPow, twoPow_mul_twoPow]; exact ex _ _ (by norm_num) (by norm_num)
  · rw [L, hh2, hk, hD, q2, twoPow_mul_twoPow, twoPow_mul_twoPow]; exact ex _ _ (by norm_num) (by norm_num)
  · rw [L4, hm, hh, q1, twoPow_mul_twoPow, twoPow_mul_twoPow]; exact lg _ _ (by norm_num) (by norm_num)
  · rw [hm]; exact twoPow_rpow_le (by norm_num)
  · rw [hm, hf, twoPow_pow]; exact P_le (by norm_num)
  · rw [hk, hf]; exact P_le (by norm_num)
  · rw [L2, L, hm, hf, hk, twoPow_pow, twoPow_mul_twoPow, twoPow_mul_twoPow, twoPow_mul_twoPow]; exact P_le (by norm_num)
  · rw [hk]; exact twoPow_le_rpow (by norm_num)
  · rw [L2]; exact l2
  · rw [L, hk, hf, hD, twoPow_mul_twoPow, twoPow_mul_twoPow]; exact twoPow_rpow_le (by norm_num)
  · rw [L2, hD]; exact lg _ _ (by norm_num) (by norm_num)
  · have hr : (R.r : ℝ) ≤ P 1092001 := by
      have h1 : R.r ≤ 2 * R.k := by have := R.m_add_three_le_k; unfold Ranks.r; omega
      have h2 : (R.r : ℝ) ≤ 2 * R.k := by exact_mod_cast h1
      rwa [hk, q1, twoPow_mul_twoPow] at h2
    have hr19 : (R.r : ℝ) ^ 19 ≤ P 1092001 ^ 19 := pow_le_pow_left₀ (by positivity) hr 19
    rw [locP_mono₂, L, hf, hh]
    have := twoPow_pos 12; have := twoPow_pos 489601; have := twoPow_pos 1200
    calc _ ≤ P 12 * P 1092001 ^ 19 * P 489601 ^ 5 * P 1200 := by gcongr
      _ ≤ _ := by rw [twoPow_pow, twoPow_pow, twoPow_mul_twoPow, twoPow_mul_twoPow, twoPow_mul_twoPow, q1, twoPow_mul_twoPow]; exact P_le (by norm_num)
end GlobalTheory.Diag.PG.Model
