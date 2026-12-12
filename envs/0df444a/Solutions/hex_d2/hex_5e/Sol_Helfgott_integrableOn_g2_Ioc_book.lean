-- Prove2me | solution 1 for Helfgott.integrableOn_g2_Ioc_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T05:53:16.151863+00:00
-- url     : https://prove2.me/submissions/e984924c-de11-4497-902a-4708453d7bcd

import Mathlib
import Definitions.hex_5c.hex_21.Def_V2T9_T2Defs

open Real Finset MeasureTheory
open ArithmeticFunction (moebius sigma)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TernaryGoldbach.MinorArcs


theorem g2_eq_zero_of_lt_one {y : ℝ} (hy : y < 1) : g2 y = 0 := by
  unfold g2; rw [Nat.floor_eq_zero.2 hy]; simp

theorem abs_g2_le (y : ℝ) : |g2 y| ≤ (⌊y⌋₊ : ℝ) ^ 2 := by
  unfold g2
  have h1 : ∀ r₁ ∈ Icc 1 ⌊y⌋₊, ∀ r₂ ∈ Icc 1 ⌊y⌋₊,
      |(if Nat.Coprime r₁ r₂ ∧ Odd (r₁ * r₂) then (μ r₁ : ℝ) * μ r₂ / ((σ 1 r₁ : ℝ) * σ 1 r₂) else 0)|
        ≤ 1 := by
    intro r₁ hr₁ r₂ hr₂
    split_ifs
    · have hs₁ : (1 : ℝ) ≤ σ 1 r₁ := by
        have := ArithmeticFunction.sigma_pos 1 r₁ (by have := (mem_Icc.1 hr₁).1; omega)
        exact_mod_cast this
      have hs₂ : (1 : ℝ) ≤ σ 1 r₂ := by
        have := ArithmeticFunction.sigma_pos 1 r₂ (by have := (mem_Icc.1 hr₂).1; omega)
        exact_mod_cast this
      have hm₁ : |(μ r₁ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hm₂ : |(μ r₂ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (σ 1 r₁ : ℝ) * σ 1 r₂),
        div_le_one (by positivity)]
      nlinarith [abs_nonneg (μ r₁ : ℝ), abs_nonneg (μ r₂ : ℝ)]
    · simp
  calc |∑ r₁ ∈ Icc 1 ⌊y⌋₊, ∑ r₂ ∈ Icc 1 ⌊y⌋₊, _|
      ≤ ∑ r₁ ∈ Icc 1 ⌊y⌋₊, ∑ r₂ ∈ Icc 1 ⌊y⌋₊, (1 : ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r₁ hr₁ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r₂ hr₂ => h1 r₁ hr₁ r₂ hr₂)
    _ = (⌊y⌋₊ : ℝ) ^ 2 := by simp; ring

theorem integrableOn_g2_Ioc (a b : ℝ) (_hb : 0 ≤ b) : IntegrableOn g2 (Set.Ioc a b) := by
  refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top measurable_g2.aestronglyMeasurable
    ((⌊b⌋₊ : ℝ) ^ 2) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun y hy => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_g2_le y).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2)
  exact_mod_cast Nat.floor_le_floor hy.2


end TernaryGoldbach.MinorArcs

theorem solution (a b : ℝ) (hb : 0 ≤ b) :
    MeasureTheory.IntegrableOn TernaryGoldbach.MinorArcs.g2 (Set.Ioc a b) := by
  exact TernaryGoldbach.MinorArcs.integrableOn_g2_Ioc a b hb
