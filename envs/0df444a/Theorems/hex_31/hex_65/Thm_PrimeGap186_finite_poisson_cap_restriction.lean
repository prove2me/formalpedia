-- Prove2me | Theorems.hex_31.hex_65.Thm_PrimeGap186_finite_poisson_cap_restriction
-- name    : PrimeGap186.finite_poisson_cap_restriction
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:36:17.456759+00:00
-- url     : https://prove2.me/theorems/31652b1c-9402-5a22-8892-dbd43aa7b3c5
-- title:
--   Exact cap restriction of the weighted finite Poisson law
-- statement:
--   For a nonnegative cap, the unnormalized law restricted to configurations of zero mass above the cap is the Poisson law of the restricted intensity times the exponential of the change in total intensity. This includes zero intensity and arbitrary nonnegative measurable tests.
-- source:
--   Single-band insertion subgoal, Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/0a0a6d2b-57e3-5ea4-a661-e4d99801f56c . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal

namespace PrimeGap186

theorem finite_poisson_cap_restriction (μ ν : FiniteMeasure ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hν : (ν : Measure ℝ) = (μ : Measure ℝ).restrict (Set.Iic c))
    (f : FiniteMeasure ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, (if (a : Measure ℝ) (Set.Ioi c) = 0 then f a else 0) ∂finitePoissonLaw μ) =
      ENNReal.ofReal (Real.exp ((ν.mass:ℝ) - (μ.mass:ℝ))) * ∫⁻ a, f a ∂finitePoissonLaw ν := by sorry

end PrimeGap186
