-- Prove2me | Theorems.hex_25.hex_59.Thm_Renaud2019_Parisian_Bridges_poissonRuinMeasurable
-- name    : Renaud2019.Parisian.Bridges.poissonRuinMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:55:27.293623+00:00
-- url     : https://prove2.me/theorems/25599689-d303-55b1-a1c5-a3b0983778f5
-- title:
--   Measurability of first negative Poisson observation
-- statement:
--   For a fixed measurable surplus path, the first negative observation is a countable infimum of measurable times, with infinity used when the observation is nonnegative.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.poissonRuinMeasurable {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (T : ℕ → Ξ → ℝ≥0) (hT : ∀ n, Measurable (T n))
    (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (hU : Measurable (fun t => U t ω)) :
    Measurable (poissonRuin U T ω) := by sorry
