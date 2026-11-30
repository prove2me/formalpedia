-- Prove2me | solution 1 for ThreeSum.WeightedFrozenQueryCost.work_gibbs_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:26:00.656656+00:00
-- url     : https://prove2.me/submissions/1316b7bd-01f9-4f60-9572-7a4411ca47d4

import Definitions.hex_e6.hex_f6.Def_Submission_Weighted_Cache
import Definitions.hex_24.hex_fe.Def_Submission_Weighted_NearEnumeration
import Definitions.hex_ef.hex_d1.Def_Submission_Weighted_NearBankEnumeration
import Definitions.hex_61.hex_2c.Def_Submission_ThreeSum_TernaryBank
import Definitions.hex_a7.hex_9f.Def_Submission_ThreeSum_TernaryFrozenQueryCost
import Definitions.hex_8c.hex_24.Def_Submission_Weighted_FrozenQueryCost
import Theorems.hex_1b.hex_bb.Thm_ThreeSum_WeightedFrozenQueryCost_work_le_capWord_card
import Theorems.hex_a2.hex_c2.Thm_ThreeSum_WeightedFrozenQueryCost_polynomial_product_counts
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_a5.hex_07.Thm_ThreeSum_TernaryBankEnumeration_wordList_length
import Theorems.hex_42.hex_be.Thm_ThreeSum_TernaryBankEnumeration_wordList_sum
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_c5.hex_b3.Thm_ThreeSum_TernaryFrozenQueryCost_work_le_capWord_card
import Theorems.hex_3f.hex_0d.Thm_ThreeSum_TernaryNearEnumeration_codes_length
import Theorems.hex_f0.hex_1f.Thm_ThreeSum_TernaryNearEnumeration_mem_digits
import Theorems.hex_63.hex_8d.Thm_ThreeSum_WeightedAddresses_codes_length
import Theorems.hex_b6.hex_11.Thm_ThreeSum_WeightedBankEnumeration_mem_bank
import Theorems.hex_b6.hex_c9.Thm_ThreeSum_WeightedBankEnumeration_wordList_cost
import Theorems.hex_e0.hex_1f.Thm_ThreeSum_WeightedBankEnumeration_wordList_length
import Theorems.hex_29.hex_ee.Thm_ThreeSum_WeightedEnumeration_digitCost_one
import Theorems.hex_f4.hex_d2.Thm_ThreeSum_WeightedEnumeration_digitCost_two
import Theorems.hex_82.hex_5e.Thm_ThreeSum_WeightedEnumeration_digitCost_zero
import Theorems.hex_46.hex_e5.Thm_ThreeSum_WeightedEnumeration_mem_digits
import Theorems.hex_65.hex_b6.Thm_ThreeSum_WeightedNearBankEnumeration_mem_nearWords
import Theorems.hex_6c.hex_4b.Thm_ThreeSum_WeightedNearEnumeration_codes_length
import Theorems.hex_be.hex_66.Thm_ThreeSum_WeightedNearEnumeration_mem_digits
import Theorems.hex_a0.hex_f3.Thm_WeightedCache_near_card_gibbs
import Theorems.hex_99.hex_8e.Thm_WeightedCache_ternary_digit_polynomial
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_length
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_sum
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.TernaryNearEnumeration.codes_length
attribute [local simp] ThreeSum.TernaryNearEnumeration.mem_digits
attribute [local simp] ThreeSum.WeightedAddresses.codes_length
attribute [local simp] ThreeSum.WeightedBankEnumeration.mem_bank
attribute [local simp] ThreeSum.WeightedBankEnumeration.wordList_cost
attribute [local simp] ThreeSum.WeightedBankEnumeration.wordList_length
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_one
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_two
attribute [local simp] ThreeSum.WeightedEnumeration.digitCost_zero
attribute [local simp] ThreeSum.WeightedEnumeration.mem_digits
attribute [local simp] ThreeSum.WeightedNearBankEnumeration.mem_nearWords
attribute [local simp] ThreeSum.WeightedNearEnumeration.codes_length
attribute [local simp] ThreeSum.WeightedNearEnumeration.mem_digits



set_option autoImplicit false
open ThreeSum ThreeSum.WeightedFrozenQueryCost
open Finset WeightedCache WeightedEnumeration
namespace ThreeSum.WeightedFrozenQueryCost
theorem _root_.solution {N : ℕ} (T : ℕ) (coords : List (Fin N))
    (hcoords : coords.Nodup) (R : Word N) (z : ℝ) (hz : 0≤z) (hz1 : z≤1) :
    (work T coords R : ℝ)*z^(cacheCost R+1024-T) ≤
      (coords.length+1)*(1+z^512)^TernaryJointType.digitCount (capWord coords R) 1 *
        (1+z^513+z^1025)^TernaryJointType.digitCount (capWord coords R) 2 := by
  have hwork : (work T coords R : ℝ)≤
      (coords.length+1)*(WeightedNearBankEnumeration.nearWords (capWord coords R) (cacheCost R+1024-T)).card := by
    exact_mod_cast work_le_capWord_card T coords hcoords R
  have hg := WeightedCache.near_card_gibbs ![0,512,1025] (capWord coords R)
    (cacheCost R+1024-T) z hz hz1
  have hp : (∏ i : Fin coords.length, ∑ r : Fin 3,
      WeightedCache.digitWeight ![0,512,1025] z (capWord coords R i) r) =
      (1+z^512)^TernaryJointType.digitCount (capWord coords R) 1 *
        (1+z^513+z^1025)^TernaryJointType.digitCount (capWord coords R) 2 := by
    rw [←polynomial_product_counts]
    apply prod_congr rfl
    intro i _
    exact WeightedCache.ternary_digit_polynomial 512 1025 z _
  rw [hp] at hg
  calc
    _ ≤ ((coords.length+1)*(WeightedNearBankEnumeration.nearWords (capWord coords R)
        (cacheCost R+1024-T)).card)*z^(cacheCost R+1024-T) :=
      mul_le_mul_of_nonneg_right hwork (pow_nonneg hz _)
    _ = (coords.length+1)*((WeightedNearBankEnumeration.nearWords (capWord coords R)
        (cacheCost R+1024-T)).card*z^(cacheCost R+1024-T)) := by ring
    _ ≤ _ := by
      simpa only [WeightedNearBankEnumeration.nearWords,mul_assoc] using
        mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ)≤coords.length+1)
end ThreeSum.WeightedFrozenQueryCost
