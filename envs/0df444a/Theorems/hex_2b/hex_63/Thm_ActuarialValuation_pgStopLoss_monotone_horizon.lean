-- Prove2me | Theorems.hex_2b.hex_63.Thm_ActuarialValuation_pgStopLoss_monotone_horizon
-- name    : ActuarialValuation.pgStopLoss_monotone_horizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T15:57:52.587202+00:00
-- url     : https://prove2.me/theorems/2b632779-7458-40c9-9408-675ec05f5a45
-- title:
--   Aggregate moments, solvency and recursive valuation: pgStopLoss_monotone_horizon
-- statement:
--   Adding more nonnegative aggregate claims cannot decrease truncated expected stop loss. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \begin{aligned}\text{Adding more nonnegative aggregate claims cannot decrease} \\ \text{truncated expected stop loss.}\end{aligned}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 397. Harry H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results on Recursive Evaluation of Compound Distributions, https://doi.org/10.1017/S0515036100006802; S. D. Promislow, Fundamentals of Actuarial Mathematics (2015), chapter 21. Parent topic: Finite-support Panjer counting law, severity convolution powers, aggregate distribution by genuine random-sum weights and corrected zero-severity Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/journals/astin-bulletin-journal-of-the-iaa/article/recursive-evaluation-of-a-family-of-compound-distributions/BD6628F3853600A8F79C6A45E92938CB

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_ca.hex_5f.Def_actuarial_pgStopLoss

namespace ActuarialValuation

theorem pgStopLoss_monotone_horizon (p f : ℕ → ℝ) (m k : ℕ) (d : ℝ) (hp : ∀ j, 0 ≤ p j) (hf : ∀ j, 0 ≤ f j) : pgStopLoss p f m k d ≤ pgStopLoss p f m (k+1) d := by sorry

end ActuarialValuation
