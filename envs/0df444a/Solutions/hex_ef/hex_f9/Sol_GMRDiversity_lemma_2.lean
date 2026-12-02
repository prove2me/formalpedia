-- Prove2me | solution 1 for GMRDiversity.lemma_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:57:06.22216+00:00
-- url     : https://prove2.me/submissions/46f894dc-83b7-4ac0-a58c-3550928aee78
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b7.hex_6b.Def_GMRDiversity_value
import Theorems.hex_ef.hex_c6.Thm_GMRDiversity_lemma_2_small_w
import Theorems.hex_bb.hex_54.Thm_GMRDiversity_lemma_2_query_count
import Theorems.hex_16.hex_08.Thm_GMRDiversity_lemma_2_truncation

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive

theorem chk_lemma_2 : ∃ C : ℝ, 0 < C ∧ ∀ n w : ℕ, 2 ≤ n → 1 ≤ w → w ≤ n →
    ∃ π : LivePoolPolicy n w, π.RetainsQueried ∧
      ∃ T : ℕ, (T : ℝ) ≤ C * ((w : ℝ) + 2 ^ (n - w)) ∧ 2 / 3 ≤ value π T := by
  obtain ⟨C₀, hC₀, hq⟩ := lemma_2_query_count
  refine ⟨max (3 * C₀ + 1) 48, by positivity, ?_⟩
  intro n w hn hw hwn
  by_cases h5 : 5 ≤ w
  · obtain ⟨π, hR, hE⟩ := hq n w h5 hwn
    refine ⟨π, hR, ⌈3 * (C₀ * ((w : ℝ) + 2 ^ (n - w)))⌉₊, ?_, lemma_2_truncation π _ hE⟩
    have hX : (1 : ℝ) ≤ (w : ℝ) + 2 ^ (n - w) := by
      have : (1 : ℝ) ≤ 2 ^ (n - w) := one_le_pow₀ (by norm_num)
      have : (0 : ℝ) ≤ w := by positivity
      linarith
    have hc := Nat.ceil_lt_add_one (a := 3 * (C₀ * ((w : ℝ) + 2 ^ (n - w)))) (by positivity)
    have hm : 3 * C₀ + 1 ≤ max (3 * C₀ + 1) 48 := le_max_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hm (by linarith : (0:ℝ) ≤ (w : ℝ) + 2 ^ (n - w))]
  · obtain ⟨hR, hV, -, hP, hT⟩ := lemma_2_small_w n w
    have hw4 : w ≤ 4 := by omega
    refine ⟨genOnly n w, hR, 3 * 2 ^ n, ?_, hT⟩
    have h16 := hP hw4
    have hX : (2 : ℝ) ^ (n - w) ≤ (w : ℝ) + 2 ^ (n - w) := by
      have : (0 : ℝ) ≤ w := by positivity
      linarith
    have : ((3 * 2 ^ n : ℕ) : ℝ) = 3 * 2 ^ n := by push_cast; ring
    rw [this]
    have h48 : (3 : ℝ) * 2 ^ n ≤ 48 * 2 ^ (n - w) := by linarith
    have hm : (48 : ℝ) ≤ max (3 * C₀ + 1) 48 := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ (w : ℝ) + 2 ^ (n - w)), (by positivity : (0:ℝ) ≤ 2 ^ (n - w))]

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_2 := @GMRDiversity.chk_lemma_2
