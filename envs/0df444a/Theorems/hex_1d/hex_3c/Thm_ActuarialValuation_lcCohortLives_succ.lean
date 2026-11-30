-- Prove2me | Theorems.hex_1d.hex_3c.Thm_ActuarialValuation_lcCohortLives_succ
-- name    : ActuarialValuation.lcCohortLives_succ
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T10:01:50.318667+00:00
-- url     : https://prove2.me/theorems/1d3c1263-d413-48b4-869c-4fa5cdf64490
-- title:
--   Projected cohort survival and one-period insured loss: lcCohortLives_succ
-- statement:
--   Expected survivors reduce by the appropriate cohort annual mortality rate. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   l_{n+1}=l_n(1-q_n)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 659. Ronald D. Lee and Lawrence R. Carter, Modeling and Forecasting U.S. Mortality, Journal of the American Statistical Association 87 (1992), pp. 659–671, https://doi.org/10.1080/01621459.1992.10475265; U.S. Social Security Administration, Out-of-Sample Performance of Stochastic Methods in Forecasting Age-Specific Mortality Rates (2008), https://www.ssa.gov/policy/docs/workingpapers/wp111.html. Parent topic: Age-period Lee-Carter mortality surface, log-linear mortality rate ratios, finite deterministic projection and cohort survival valuation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1080/01621459.1992.10475265

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_32.hex_7e.Def_actuarial_lcCohortLives

namespace ActuarialValuation

theorem lcCohortLives_succ (initial : ℝ) (q : ℕ → ℝ) (n : ℕ) : lcCohortLives initial q (n+1) = lcCohortLives initial q n * (1-q n) := by sorry

end ActuarialValuation
