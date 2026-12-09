-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.oriented_gap_sum_of_compact
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:52:57.818689+00:00
-- url     : https://prove2.me/submissions/e2a276da-6a44-4195-970c-d8389aaf5cb8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
import Theorems.hex_21.hex_ad.Thm_Prove2MeUpperLowerLurothInterval_oriented_gap_lemma_sum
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
  refine oriented_gap_lemma_sum (upperDigitSet k) (closure (lowerDigitSet k)) _ _ _ _ t hA hS gA gS ?_ ?_ ?_ hthick.2 hthick.1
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
