-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_root_fragment_leaf_combination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:00:28.226944+00:00
-- url     : https://prove2.me/submissions/46fb73d6-92d2-4677-b8b7-b42fe46f7b45

import Mathlib

open Finset

namespace MMG3Aux

lemma sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt hx; have := Real.sq_sqrt hy
  nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

lemma sqrt_cmul {c z : ℝ} (hc : 0 ≤ c) : Real.sqrt (c * z) = Real.sqrt c * Real.sqrt z :=
  Real.sqrt_mul hc z

end MMG3Aux

open MMG3Aux

theorem solution {ι : Type*} (R : Finset ι) (n L : ℝ) (hn : 0 < n) (hL : 0 ≤ L)
    (s a t p q ph qh : ι → ℝ)
    (hs : ∀ v ∈ R, 0 < s v) (ha : ∀ v ∈ R, 0 ≤ a v) (ht : ∀ v ∈ R, 0 ≤ t v)
    (hph : ∀ v ∈ R, ph v = s v / n)
    (hq0 : ∀ v ∈ R, 0 ≤ q v) (hq1 : ∀ v ∈ R, q v ≤ 1)
    (h2 : ∀ v ∈ R, q v - qh v ≤ Real.sqrt (((a v + t v) * Real.log 2 + L) / (2 * s v)))
    (h3 : ∀ v ∈ R, p v - ph v ≤
      ph v * (Real.sqrt (2 * (a v * Real.log 2 + L) / s v) + 2 * (a v * Real.log 2 + L) / s v)) :
    ∑ v ∈ R, p v * q v - ∑ v ∈ R, ph v * qh v ≤
      ∑ v ∈ R, s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
        (Real.sqrt (2 * Real.log 2) + Real.sqrt (Real.log 2 / 2)) * Real.sqrt (a v / s v) +
        2 * Real.log 2 * (a v / s v) + 2 * L / s v + 3 / Real.sqrt 2 * Real.sqrt (L / s v)) ∧
    ∑ v ∈ R, p v * q v - ∑ v ∈ R, ph v * qh v ≤
      ∑ v ∈ R, s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
        2 * Real.sqrt (a v / s v) + 2 * (a v / s v) + 3 / Real.sqrt 2 * Real.sqrt (L / s v) +
        2 * L / s v) := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  -- the per-leaf bound
  have leaf : ∀ v ∈ R, p v * q v - ph v * qh v ≤ s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
        (Real.sqrt (2 * Real.log 2) + Real.sqrt (Real.log 2 / 2)) * Real.sqrt (a v / s v) +
        2 * Real.log 2 * (a v / s v) + 2 * L / s v + 3 / Real.sqrt 2 * Real.sqrt (L / s v)) := by
    intro v hv
    have sv := hs v hv; have av := ha v hv; have tv := ht v hv
    have phv : 0 ≤ ph v := by rw [hph v hv]; positivity
    set B3 := Real.sqrt (2 * (a v * Real.log 2 + L) / s v) + 2 * (a v * Real.log 2 + L) / s v
    set B2 := Real.sqrt (((a v + t v) * Real.log 2 + L) / (2 * s v))
    have hB3 : 0 ≤ B3 := by positivity
    have e : p v * q v - ph v * qh v = (p v - ph v) * q v + ph v * (q v - qh v) := by ring
    have t1 : (p v - ph v) * q v ≤ ph v * B3 := by
      by_cases hpp : 0 ≤ p v - ph v
      · calc (p v - ph v) * q v ≤ (p v - ph v) * 1 := mul_le_mul_of_nonneg_left (hq1 v hv) hpp
          _ ≤ ph v * B3 := by rw [mul_one]; exact h3 v hv
      · push Not at hpp
        have : (p v - ph v) * q v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpp.le (hq0 v hv)
        have : 0 ≤ ph v * B3 := mul_nonneg phv hB3
        linarith
    have t2 : ph v * (q v - qh v) ≤ ph v * B2 := mul_le_mul_of_nonneg_left (h2 v hv) phv
    -- bound B3 + B2
    have b3 : B3 ≤ Real.sqrt (2 * Real.log 2) * Real.sqrt (a v / s v) +
        Real.sqrt 2 * Real.sqrt (L / s v) + 2 * Real.log 2 * (a v / s v) + 2 * L / s v := by
      have e1 : 2 * (a v * Real.log 2 + L) / s v = 2 * Real.log 2 * (a v / s v) + 2 * (L / s v) := by
        field_simp
      have hsq := sqrt_add_le' (show 0 ≤ 2 * Real.log 2 * (a v / s v) by positivity)
        (show 0 ≤ 2 * (L / s v) by positivity)
      have hm1 : Real.sqrt (2 * Real.log 2 * (a v / s v)) =
          Real.sqrt (2 * Real.log 2) * Real.sqrt (a v / s v) := Real.sqrt_mul (by positivity) _
      have hm2 : Real.sqrt (2 * (L / s v)) = Real.sqrt 2 * Real.sqrt (L / s v) :=
        Real.sqrt_mul (by norm_num) _
      rw [hm1, hm2] at hsq
      have e4 : 2 * (L / s v) = 2 * L / s v := by ring
      simp only [B3]; rw [e1]
      linarith
    have b2 : B2 ≤ Real.sqrt (Real.log 2 * t v / (2 * s v)) +
        Real.sqrt (Real.log 2 / 2) * Real.sqrt (a v / s v) +
        (1 / Real.sqrt 2) * Real.sqrt (L / s v) := by
      have e1 : ((a v + t v) * Real.log 2 + L) / (2 * s v) =
          (Real.log 2 * t v / (2 * s v) + (Real.log 2 / 2) * (a v / s v)) + (1 / 2) * (L / s v) := by
        field_simp; ring
      have h1 := sqrt_add_le' (show 0 ≤ Real.log 2 * t v / (2 * s v) + (Real.log 2 / 2) * (a v / s v)
        by positivity) (show 0 ≤ (1 / 2) * (L / s v) by positivity)
      have h2 := sqrt_add_le' (show 0 ≤ Real.log 2 * t v / (2 * s v) by positivity)
        (show 0 ≤ (Real.log 2 / 2) * (a v / s v) by positivity)
      rw [sqrt_cmul (by positivity)] at h2
      rw [sqrt_cmul (by norm_num), Real.sqrt_div' 1 (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_one] at h1
      simp only [B2]; rw [e1]; linarith
    have hc : Real.sqrt 2 + 1 / Real.sqrt 2 = 3 / Real.sqrt 2 := by
      have h0 : 0 < Real.sqrt 2 := by positivity
      field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [e, ← hph v hv]
    have : ph v * B3 + ph v * B2 ≤ ph v * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
        (Real.sqrt (2 * Real.log 2) + Real.sqrt (Real.log 2 / 2)) * Real.sqrt (a v / s v) +
        2 * Real.log 2 * (a v / s v) + 2 * L / s v + 3 / Real.sqrt 2 * Real.sqrt (L / s v)) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ phv
      rw [← hc]; nlinarith
    linarith
  have main : ∑ v ∈ R, p v * q v - ∑ v ∈ R, ph v * qh v ≤
      ∑ v ∈ R, s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
        (Real.sqrt (2 * Real.log 2) + Real.sqrt (Real.log 2 / 2)) * Real.sqrt (a v / s v) +
        2 * Real.log 2 * (a v / s v) + 2 * L / s v + 3 / Real.sqrt 2 * Real.sqrt (L / s v)) := by
    rw [← sum_sub_distrib]; exact sum_le_sum leaf
  refine ⟨main, main.trans (sum_le_sum fun v hv => ?_)⟩
  have sv := hs v hv; have av := ha v hv
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- numeric constants
  have c1 : Real.sqrt (2 * Real.log 2) + Real.sqrt (Real.log 2 / 2) ≤ 2 := by
    have h1 : Real.sqrt (2 * Real.log 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (Real.log 2 / 2) ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt 2 + Real.sqrt (1 / 2) = 3 / Real.sqrt 2 := by
      rw [Real.sqrt_div' 1 (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_one]
      have h0 : 0 < Real.sqrt 2 := by positivity
      field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
    -- sharper: log 2 < 0.6932 gives sqrt(1.3864) + sqrt(0.3466) < 1.18 + 0.59 < 2
    have l : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
    have s1 : Real.sqrt (2 * Real.log 2) ≤ 1.18 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    have s2 : Real.sqrt (Real.log 2 / 2) ≤ 0.59 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    linarith
  have c2 : 2 * Real.log 2 ≤ 2 := by linarith
  have := mul_le_mul_of_nonneg_right c1 (Real.sqrt_nonneg (a v / s v))
  have := mul_le_mul_of_nonneg_right c2 (show 0 ≤ a v / s v by positivity)
  linarith
