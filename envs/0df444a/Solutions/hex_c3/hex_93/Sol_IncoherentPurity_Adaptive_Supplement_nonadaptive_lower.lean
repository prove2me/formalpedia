-- Prove2me | solution 1 for IncoherentPurity.Adaptive.Supplement.nonadaptive_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:34:30.804796+00:00
-- url     : https://prove2.me/submissions/6b630716-aeef-402f-b63a-202c2c43f3a2

import Definitions.hex_e1.hex_35.Def_IncoherentPurity_Adaptive_Supplement_Spike
import Theorems.hex_d1.hex_b7.Thm_IncoherentPurity_Adaptive_mixedness_lower
import Theorems.hex_73.hex_a1.Thm_IncoherentPurity_Adaptive_Supplement_nonadaptive_precision_lower

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive IncoherentPurity.Adaptive.Supplement

theorem solution : ∃ (c ε₀ : ℝ) (d₀ : ℕ),
  0 < c ∧ 0 < ε₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ (N : ℕ) (P : Protocol d), IsNonadaptive P → Succeeds P N ε →
    c * max ((d : ℝ)*Real.sqrt d/ε) ((d : ℝ)/ε^2) ≤ (N : ℝ) := by
  obtain ⟨c1, e1, d1, hc1, he1, hd1, h1⟩ := mixedness_lower
  obtain ⟨e2, he2, -, h2⟩ := nonadaptive_precision_lower
  refine ⟨min c1 (1/576), min e1 e2, max d1 16, lt_min hc1 (by norm_num), lt_min he1 he2,
    lt_max_of_lt_left hd1, ?_⟩
  intro d hd ε hε hεle N P hna hS
  have a1 := h1 d (le_trans (le_max_left _ _) hd) ε hε (le_trans hεle (min_le_left _ _)) N P hS
  have a2 := h2 d (le_trans (le_max_right _ _) hd) ε hε (le_trans hεle (min_le_right _ _)) N P hna hS
  have p1 : 0 ≤ (d : ℝ)*Real.sqrt d/ε := by positivity
  have p2 : 0 ≤ (d : ℝ)/ε^2 := by positivity
  rcases le_total ((d : ℝ)*Real.sqrt d/ε) ((d : ℝ)/ε^2) with h | h
  · rw [max_eq_right h]
    have : (d:ℝ)/(576*ε^2) = 1/576 * ((d : ℝ)/ε^2) := by field_simp
    rw [this] at a2
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) p2) a2
  · rw [max_eq_left h]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) p1) a1
