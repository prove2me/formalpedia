-- Prove2me | solution 1 for MetricTSPSublinear.lemma_4_3_charging
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:53:55.400072+00:00
-- url     : https://prove2.me/submissions/26e676d5-6d1e-4db4-8dd4-434a1432045b

import Mathlib

open Finset

theorem solution {Ed : Type} [Fintype Ed] (w : Ed → ℝ) (c : Ed → ℕ) (M K : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hc : ∀ e, 1 ≤ c e)
    (hW : ∑ e, (c e : ℝ) * w e ≤ M) (hK : ∑ e, w e = K) :
    ∑ e ∈ Finset.univ.filter (fun e => 2 ≤ c e), w e ≤ M - K ∧
    K - (M - K) ≤ ∑ e ∈ Finset.univ.filter (fun e => c e = 1), w e := by
  classical
  -- W ≥ w(F) + w(E2)
  have hpt : ∀ e, w e + (if 2 ≤ c e then w e else 0) ≤ (c e : ℝ) * w e := by
    intro e
    split_ifs with h
    · have : (2 : ℝ) ≤ c e := by exact_mod_cast h
      nlinarith [hw e]
    · have : c e = 1 := by have := hc e; omega
      simp [this]
  have hsum : ∑ e, w e + ∑ e ∈ univ.filter (fun e => 2 ≤ c e), w e ≤ ∑ e, (c e : ℝ) * w e := by
    rw [sum_filter, ← sum_add_distrib]; exact sum_le_sum fun e _ => hpt e
  have h1 : ∑ e ∈ univ.filter (fun e => 2 ≤ c e), w e ≤ M - K := by linarith
  refine ⟨h1, ?_⟩
  have hsplit : ∑ e, w e = ∑ e ∈ univ.filter (fun e => c e = 1), w e +
      ∑ e ∈ univ.filter (fun e => 2 ≤ c e), w e := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro e _
    have := hc e
    by_cases h : c e = 1
    · simp [h]
    · have h2 : 2 ≤ c e := by omega
      simp [h, h2]
  linarith
