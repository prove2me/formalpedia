-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_root_fragment_leaf_combination_claim
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:00:28.193969+00:00
-- url     : https://prove2.me/submissions/c2cac10f-67aa-45d2-b2c8-01c41e7940cb

import Mathlib

open Finset

theorem solution : ¬ (∀ (ι : Type) (R : Finset ι) (n L : ℝ), 0 < n → 0 ≤ L →
    ∀ (s a t p q ph qh : ι → ℝ),
    (∀ v ∈ R, 0 < s v) → (∀ v ∈ R, 0 ≤ a v) → (∀ v ∈ R, 0 ≤ t v) →
    (∀ v ∈ R, ph v = s v / n) →
    (∀ v ∈ R, 0 ≤ q v) → (∀ v ∈ R, q v ≤ 1) →
    (∀ v ∈ R, q v - qh v ≤ Real.sqrt (((a v + t v) * Real.log 2 + L) / (2 * s v))) →
    (∀ v ∈ R, p v - ph v ≤
      ph v * (Real.sqrt (2 * (a v * Real.log 2 + L) / s v) + 2 * (a v * Real.log 2 + L) / s v)) →
    ∑ v ∈ R, p v * q v - ∑ v ∈ R, ph v * qh v ≤
      ∑ v ∈ R, s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
        2 * Real.sqrt (a v / s v) + 2 * (a v / s v) + 2 * Real.sqrt (L / s v) + 2 * L / s v)) := by
  intro H
  set L : ℝ := 20000
  set B3 := Real.sqrt (2 * (1 * Real.log 2 + L) / 1) + 2 * (1 * Real.log 2 + L) / 1
  set B2 := Real.sqrt (((1 + 1) * Real.log 2 + L) / (2 * 1))
  have h := H Unit univ 1 L one_pos (by norm_num) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 1 + B3) (fun _ => 1) (fun _ => 1) (fun _ => 1 - B2)
    (fun _ _ => one_pos) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
    (fun _ _ => by norm_num) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun _ _ => by simp [B2]) (fun _ _ => by simp [B3])
  simp only [Fintype.univ_unit, sum_singleton] at h
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have e1 : Real.sqrt (2 * L) = 200 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num [L]
  have e2 : Real.sqrt (L / 2) = 100 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num [L]
  have e3 : Real.sqrt L ≤ 141.5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num [L]
  have g1 : 200 ≤ Real.sqrt (2 * (1 * Real.log 2 + L) / 1) := by
    rw [← e1]; exact Real.sqrt_le_sqrt (by linarith)
  have g2 : 100 ≤ B2 := by
    rw [← e2]; exact Real.sqrt_le_sqrt (by linarith)
  have g3 : Real.sqrt (Real.log 2 * 1 / (2 * 1)) ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have g4 : Real.sqrt (1 / 1 : ℝ) = 1 := by norm_num
  have g5 : Real.sqrt (L / 1) = Real.sqrt L := by norm_num
  rw [g4, g5] at h
  simp only [B3] at h
  nlinarith
