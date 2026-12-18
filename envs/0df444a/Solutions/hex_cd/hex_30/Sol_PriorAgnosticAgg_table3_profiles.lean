-- Prove2me | solution 1 for PriorAgnosticAgg.table3_profiles
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:19:52.399481+00:00
-- url     : https://prove2.me/submissions/1c496f9e-e3a8-4f67-a21a-e35d32809613

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

/-- The report probabilities, reports and omniscient forecasts of the Table 3 structures
`π_A ∘ π_A` (`Θ_A = {0, 5/6}`, `λ = 1/2`, `Pr[s_H|0] = 0`, `Pr[s_H|5/6] = 3/4`) and
`π_B ∘ π_B` (`Θ_B = {1/6, 1}`, `λ = 1/2`, `Pr[s_H|1/6] = 1/4`, `Pr[s_H|1] = 1`), as computed in the
proof of Theorem 3.4.  Signal `true` is `s_H`. -/
theorem table3_profiles :
    -- π_A: reports
    wavg ((1 - 1/2) * lik 0 false) (1/2 * lik (3/4) false) 0 (5/6) = 1/6 ∧
    wavg ((1 - 1/2) * lik 0 true) (1/2 * lik (3/4) true) 0 (5/6) = 5/6 ∧
    -- π_A: profile probabilities
    (1 - 1/2) * lik 0 false * lik 0 false + 1/2 * lik (3/4) false * lik (3/4) false = (17/32 : ℝ) ∧
    (1 - 1/2) * lik 0 true * lik 0 true + 1/2 * lik (3/4) true * lik (3/4) true = (9/32 : ℝ) ∧
    (1 - 1/2) * lik 0 false * lik 0 true + 1/2 * lik (3/4) false * lik (3/4) true = (3/32 : ℝ) ∧
    -- π_A: omniscient forecasts
    wavg ((1 - 1/2) * lik 0 false * lik 0 false) (1/2 * lik (3/4) false * lik (3/4) false) 0 (5/6) = 5/102 ∧
    wavg ((1 - 1/2) * lik 0 false * lik 0 true) (1/2 * lik (3/4) false * lik (3/4) true) 0 (5/6) = 5/6 ∧
    wavg ((1 - 1/2) * lik 0 true * lik 0 true) (1/2 * lik (3/4) true * lik (3/4) true) 0 (5/6) = 5/6 ∧
    -- π_B: reports
    wavg ((1 - 1/2) * lik (1/4) false) (1/2 * lik 1 false) (1/6) 1 = 1/6 ∧
    wavg ((1 - 1/2) * lik (1/4) true) (1/2 * lik 1 true) (1/6) 1 = 5/6 ∧
    -- π_B: profile probabilities
    (1 - 1/2) * lik (1/4) false * lik (1/4) false + 1/2 * lik 1 false * lik 1 false = (9/32 : ℝ) ∧
    (1 - 1/2) * lik (1/4) true * lik (1/4) true + 1/2 * lik 1 true * lik 1 true = (17/32 : ℝ) ∧
    (1 - 1/2) * lik (1/4) false * lik (1/4) true + 1/2 * lik 1 false * lik 1 true = (3/32 : ℝ) ∧
    -- π_B: omniscient forecasts
    wavg ((1 - 1/2) * lik (1/4) true * lik (1/4) true) (1/2 * lik 1 true * lik 1 true) (1/6) 1 = 97/102 ∧
    wavg ((1 - 1/2) * lik (1/4) false * lik (1/4) true) (1/2 * lik 1 false * lik 1 true) (1/6) 1 = 1/6 ∧
    wavg ((1 - 1/2) * lik (1/4) false * lik (1/4) false) (1/2 * lik 1 false * lik 1 false) (1/6) 1 = 1/6 := by
  simp only [lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    -- π_A: reports
    wavg ((1 - 1/2) * lik 0 false) (1/2 * lik (3/4) false) 0 (5/6) = 1/6 ∧
    wavg ((1 - 1/2) * lik 0 true) (1/2 * lik (3/4) true) 0 (5/6) = 5/6 ∧
    -- π_A: profile probabilities
    (1 - 1/2) * lik 0 false * lik 0 false + 1/2 * lik (3/4) false * lik (3/4) false = (17/32 : ℝ) ∧
    (1 - 1/2) * lik 0 true * lik 0 true + 1/2 * lik (3/4) true * lik (3/4) true = (9/32 : ℝ) ∧
    (1 - 1/2) * lik 0 false * lik 0 true + 1/2 * lik (3/4) false * lik (3/4) true = (3/32 : ℝ) ∧
    -- π_A: omniscient forecasts
    wavg ((1 - 1/2) * lik 0 false * lik 0 false) (1/2 * lik (3/4) false * lik (3/4) false) 0 (5/6) = 5/102 ∧
    wavg ((1 - 1/2) * lik 0 false * lik 0 true) (1/2 * lik (3/4) false * lik (3/4) true) 0 (5/6) = 5/6 ∧
    wavg ((1 - 1/2) * lik 0 true * lik 0 true) (1/2 * lik (3/4) true * lik (3/4) true) 0 (5/6) = 5/6 ∧
    -- π_B: reports
    wavg ((1 - 1/2) * lik (1/4) false) (1/2 * lik 1 false) (1/6) 1 = 1/6 ∧
    wavg ((1 - 1/2) * lik (1/4) true) (1/2 * lik 1 true) (1/6) 1 = 5/6 ∧
    -- π_B: profile probabilities
    (1 - 1/2) * lik (1/4) false * lik (1/4) false + 1/2 * lik 1 false * lik 1 false = (9/32 : ℝ) ∧
    (1 - 1/2) * lik (1/4) true * lik (1/4) true + 1/2 * lik 1 true * lik 1 true = (17/32 : ℝ) ∧
    (1 - 1/2) * lik (1/4) false * lik (1/4) true + 1/2 * lik 1 false * lik 1 true = (3/32 : ℝ) ∧
    -- π_B: omniscient forecasts
    wavg ((1 - 1/2) * lik (1/4) true * lik (1/4) true) (1/2 * lik 1 true * lik 1 true) (1/6) 1 = 97/102 ∧
    wavg ((1 - 1/2) * lik (1/4) false * lik (1/4) true) (1/2 * lik 1 false * lik 1 true) (1/6) 1 = 1/6 ∧
    wavg ((1 - 1/2) * lik (1/4) false * lik (1/4) false) (1/2 * lik 1 false * lik 1 false) (1/6) 1 = 1/6 :=
  table3_profiles
