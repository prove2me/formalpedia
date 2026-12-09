-- Prove2me | solution 2 for Prove2MeUpperLowerLurothInterval.oriented_gap_sum_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T12:03:34.355842+00:00
-- url     : https://prove2.me/submissions/1cfc8160-5fb1-41c2-aadd-0f82cf4710e2

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
import Theorems.hex_1b.hex_e6.Thm_Prove2MeUpperLowerLurothInterval_oriented_gap_lemma_sum_pos
import Theorems.hex_98.hex_e3.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_gapPresentation
import Theorems.hex_dc.hex_b7.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_gapPresentation

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 3 ≤ k)
    (hA : IsCompact (upperDigitSet k)) (hS : IsCompact (closure (lowerDigitSet k)))
    (hthick : 1 ≤ ((1 - diameter k) / diameter k) * (diameter k / (1 - diameter k)) ∧
      1 ≤ (((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ))) * (((k : ℝ) + diameter k) / (1 - diameter k))) :
    Set.Icc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (closure (lowerDigitSet k)) := by
  intro t ht
  obtain ⟨gA, hgA_lo, hgA_hi, hgA_gap⟩ := upperDigitSet_gapPresentation k hk
  obtain ⟨gS, hgS_lo, hgS_hi, hgS_gap⟩ := closure_lowerDigitSet_gapPresentation k hk
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdenom_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) - 1 := by nlinarith
  have hdiam_pos : 0 < diameter k := by
    unfold diameter
    exact div_pos (by linarith) hdenom_pos
  have hdiam_lt_one : diameter k < 1 := by
    unfold diameter
    rw [div_lt_one hdenom_pos]
    nlinarith
  have h1_sub : 0 < 1 - diameter k := sub_pos.mpr hdiam_lt_one
  refine oriented_gap_lemma_sum_pos (upperDigitSet k) (closure (lowerDigitSet k)) _ _ _ _ t hA hS gA gS ?_ ?_ ?_
    ⟨mul_pos (div_pos h1_sub hdiam_pos) (div_pos (by linarith) (by linarith)),
     div_pos (by linarith) h1_sub⟩
    ⟨div_pos h1_sub hdiam_pos, div_pos hdiam_pos h1_sub⟩
    hthick.2 hthick.1
  · rw [hgA_lo, hgA_hi, hgS_lo, hgS_hi]
    refine max_le (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith [ht.1, ht.2, hdiam_pos, hdiam_lt_one]
  · intro n hcon
    rw [hgA_lo, hgA_hi] at hcon
    have h1 : 1 - diameter k ≤ (gS.gaps n).2 - (gS.gaps n).1 := by linarith [hcon.1, hcon.2]
    linarith [hgS_gap n]
  · intro n hcon
    rw [hgS_lo, hgS_hi] at hcon
    have h1 : diameter k ≤ (gA.gaps n).2 - (gA.gaps n).1 := by linarith [hcon.1, hcon.2]
    linarith [hgA_gap n]
