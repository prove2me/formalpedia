-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_heuristic_prior_known_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:52:09.601311+00:00
-- url     : https://prove2.me/submissions/137cafa2-1140-4cfd-9d33-901dc5f8bc96

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

theorem binRegret_heuristic_prior_known_ge :
    (2498 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      0 1 (443/500) 0 (239/250) 1 1 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (2498 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      0 1 (443/500) 0 (239/250) 1 1 :=
  binRegret_heuristic_prior_known_ge
