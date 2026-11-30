-- Prove2me | Theorems.hex_45.hex_89.Thm_ActuarialValuation_ruCededTotal_zero
-- name    : ActuarialValuation.ruCededTotal_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T14:02:49.02221+00:00
-- url     : https://prove2.me/theorems/458979f5-8d08-4bc1-89c5-0ba8fe5b338c
-- title:
--   Stop-loss reinsurance, retained deficit and pathwise capital: ruCededTotal_zero
-- statement:
--   With no claims the reinsurer has no ceded losses. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   Y_0=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 433. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 23, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Palmowski, Ramsden and Papaioannou (2018), Parisian ruin for the dual risk process in discrete-time, https://link.springer.com/article/10.1007/s13385-018-0172-8. Parent topic: Actuarial surplus and ruin: first-passage event, claim timing, nonnegative deficit, retained loss and reinsurance comparison for finite portfolios. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_4d.hex_52.Def_actuarial_ruCededTotal

namespace ActuarialValuation

theorem ruCededTotal_zero (x : ℕ → ℝ) (d : ℝ) : ruCededTotal x d 0 = 0 := by sorry

end ActuarialValuation
