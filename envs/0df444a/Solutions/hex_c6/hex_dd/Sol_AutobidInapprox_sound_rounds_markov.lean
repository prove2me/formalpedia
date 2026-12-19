-- Prove2me | solution 1 for AutobidInapprox.sound_rounds_markov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:01:53.623659+00:00
-- url     : https://prove2.me/submissions/99f7a1c3-aac5-4c40-943c-145803e98ced

import Mathlib

noncomputable section
open Classical

theorem solution (T : ℕ) (hT : 1 ≤ T) (m : ℕ → ℝ) (A lam : ℝ) (hA : 0 < A)
    (hlam : 0 < lam) (h1 : ∀ t ∈ Finset.Icc 1 T, 1 ≤ m t)
    (havg : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, m t ≤ 1 + 2 * A) :
    (T : ℝ) * (lam - 2) / lam ≤
      (((Finset.Icc 1 T).filter (fun t => m t ≤ lam * A + 1)).card : ℝ) := by
  set s := Finset.Icc 1 T with hs
  set p : ℕ → Prop := fun t => m t ≤ lam * A + 1 with hp
  have hcardT : (s.card : ℝ) = T := by simp [hs]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  -- total excess Σ (m - 1) ≤ 2 A T
  have hsum : ∑ t ∈ s, m t ≤ (1 + 2 * A) * T := by
    have := havg
    rw [one_div, inv_mul_le_iff₀ hTpos] at this
    linarith
  have hexc : ∑ t ∈ s, (m t - 1) ≤ 2 * A * T := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardT]
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not s p (fun t => m t - 1)
  have hgood : 0 ≤ ∑ t ∈ s.filter p, (m t - 1) :=
    Finset.sum_nonneg fun t ht => by
      have := h1 t (Finset.mem_filter.1 ht).1; linarith
  have hbad : ((s.filter (fun t => ¬ p t)).card : ℝ) * (lam * A) ≤
      ∑ t ∈ s.filter (fun t => ¬ p t), (m t - 1) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht => ?_
    have := (Finset.mem_filter.1 ht).2
    simp only [hp, not_le] at this
    linarith
  have hcard := Finset.card_filter_add_card_filter_not (s := s) p
  have hcard' : ((s.filter p).card : ℝ) + ((s.filter (fun t => ¬ p t)).card : ℝ) = T := by
    rw [← hcardT]; exact_mod_cast hcard
  -- |bad| · λ ≤ 2 T
  have hb2 : ((s.filter (fun t => ¬ p t)).card : ℝ) * lam ≤ 2 * T := by
    have : ((s.filter (fun t => ¬ p t)).card : ℝ) * (lam * A) ≤ 2 * A * T := by linarith
    nlinarith
  rw [div_le_iff₀ hlam]
  nlinarith
