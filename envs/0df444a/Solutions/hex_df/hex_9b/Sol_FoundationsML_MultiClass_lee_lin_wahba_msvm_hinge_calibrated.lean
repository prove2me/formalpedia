-- Prove2me | solution 1 for FoundationsML.MultiClass.lee_lin_wahba_msvm_hinge_calibrated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:33:07.709912+00:00
-- url     : https://prove2.me/submissions/282433e3-c85b-459a-98b3-1e8736a1dd3e

import Mathlib

open Finset

theorem solution {K : ℕ} (hK : 2 ≤ K) (q : Fin K → ℝ) (hq0 : ∀ c, 0 ≤ q c)
    (hq1 : ∑ c, q c = 1) :
    let W : (Fin K → ℝ) → ℝ := fun f =>
      ∑ c, q c * ∑ k, (if k = c then 0 else max 0 (1 + f k))
    (∀ f : Fin K → ℝ, W f = ∑ k, (1 - q k) * max 0 (1 + f k)) ∧
    (∀ m : Fin K, (∀ k, q k ≤ q m) →
      (∀ f : Fin K → ℝ, ∑ k, f k = 0 → (K : ℝ) * (1 - q m) ≤ W f) ∧
      W (fun k => if k = m then (K : ℝ) - 1 else -1) = (K : ℝ) * (1 - q m) ∧
      ∀ t : Fin K, ∀ f : Fin K → ℝ, ∑ k, f k = 0 → (∀ k, f k ≤ f t) →
        (K : ℝ) * (1 - q m) + (q m - q t) ≤ W f) := by
  intro W
  have hK2 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hform : ∀ f : Fin K → ℝ, W f = ∑ k, (1 - q k) * max 0 (1 + f k) := by
    intro f
    simp only [W, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have : ∀ c, q c * (if k = c then 0 else max 0 (1 + f k)) =
        q c * max 0 (1 + f k) - (if c = k then q c * max 0 (1 + f k) else 0) := by
      intro c; by_cases h : c = k
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]; ring
    rw [sum_congr rfl fun c _ => this c, sum_sub_distrib, ← sum_mul, hq1, sum_ite_eq']
    simp; ring
  refine ⟨hform, fun m hm => ?_⟩
  have hz : ∀ f : Fin K → ℝ, ∑ k, f k = 0 → (K : ℝ) ≤ ∑ k, max 0 (1 + f k) := by
    intro f hf
    have : ∑ k, (1 + f k) = K := by
      rw [sum_add_distrib, hf, sum_const, card_univ, Fintype.card_fin]; simp
    rw [← this]; exact sum_le_sum fun k _ => le_max_right _ _
  have hw : ∀ k, 1 - q m ≤ 1 - q k := fun k => by linarith [hm k]
  have hq1' : ∀ k, q k ≤ 1 := fun k => by
    rw [← hq1]; exact single_le_sum (f := q) (fun c _ => hq0 c) (mem_univ k)
  refine ⟨fun f hf => ?_, ?_, fun t f hf hft => ?_⟩
  · rw [hform]
    calc (K : ℝ) * (1 - q m) ≤ (∑ k, max 0 (1 + f k)) * (1 - q m) := by
          exact mul_le_mul_of_nonneg_right (hz f hf) (by linarith [hq1' m])
      _ = ∑ k, (1 - q m) * max 0 (1 + f k) := by rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
      _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hw k) (le_max_left _ _)
  · rw [hform]
    have : ∀ k, (1 - q k) * max 0 (1 + (if k = m then (K : ℝ) - 1 else -1)) =
        if k = m then (1 - q m) * K else 0 := by
      intro k; by_cases h : k = m
      · subst h; simp only [if_true]; rw [max_eq_right (by linarith)]; ring
      · simp [h]
    rw [sum_congr rfl fun k _ => this k, sum_ite_eq']; simp; ring
  · rw [hform]
    have hft0 : 0 ≤ f t := by
      have h1 : ∑ k, f k ≤ ∑ _k : Fin K, f t := sum_le_sum fun k _ => hft k
      rw [hf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hKpos : (0 : ℝ) < K := by linarith
      nlinarith
    have hzt : 1 ≤ max 0 (1 + f t) := le_trans (by linarith) (le_max_right _ _)
    have hsplit : ∑ k, (1 - q k) * max 0 (1 + f k) ≥
        ∑ k, (1 - q m) * max 0 (1 + f k) + (q m - q t) * max 0 (1 + f t) := by
      have : ∀ k, (1 - q k) * max 0 (1 + f k) ≥ (1 - q m) * max 0 (1 + f k) +
          (if k = t then (q m - q t) * max 0 (1 + f t) else 0) := by
        intro k; by_cases h : k = t
        · subst h; simp only [if_true]; linarith
        · simp only [if_neg h, add_zero]
          exact mul_le_mul_of_nonneg_right (hw k) (le_max_left _ _)
      calc ∑ k, (1 - q k) * max 0 (1 + f k)
          ≥ ∑ k, ((1 - q m) * max 0 (1 + f k) +
              (if k = t then (q m - q t) * max 0 (1 + f t) else 0)) := sum_le_sum fun k _ => this k
        _ = _ := by rw [sum_add_distrib, sum_ite_eq']; simp
    have h1 : (K : ℝ) * (1 - q m) ≤ ∑ k, (1 - q m) * max 0 (1 + f k) := by
      rw [← mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_left (hz f hf) (by linarith [hq1' m])
    have h2 : q m - q t ≤ (q m - q t) * max 0 (1 + f t) := by
      have := hm t
      nlinarith
    linarith
