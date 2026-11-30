-- Prove2me | Theorems.hex_44.hex_25.Thm_ActuarialValuation_pgAggregate_count_zero
-- name    : ActuarialValuation.pgAggregate_count_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T15:51:50.438604+00:00
-- url     : https://prove2.me/theorems/4425ec69-2679-4b12-ba40-84365a94815a
-- title:
--   Discrete severity powers and genuinely compounded frequency: pgAggregate_count_zero
-- statement:
--   The one-category count support represents an empty portfolio only. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \begin{aligned}\text{The one-category count support represents an empty portfolio} \\ \text{only.}\end{aligned}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 397. Harry H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results on Recursive Evaluation of Compound Distributions, https://doi.org/10.1017/S0515036100006802; S. D. Promislow, Fundamentals of Actuarial Mathematics (2015), chapter 21. Parent topic: Finite-support Panjer counting law, severity convolution powers, aggregate distribution by genuine random-sum weights and corrected zero-severity Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/journals/astin-bulletin-journal-of-the-iaa/article/recursive-evaluation-of-a-family-of-compound-distributions/BD6628F3853600A8F79C6A45E92938CB

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_e7.hex_b5.Def_actuarial_pgPointMass
import Definitions.hex_b8.hex_85.Def_actuarial_pgAggregate

namespace ActuarialValuation

theorem pgAggregate_count_zero (p f : ℕ → ℝ) (k : ℕ) : pgAggregate p f 0 k=p 0*pgPointMass k := by sorry

end ActuarialValuation
