-- Prove2me | Theorems.hex_1c.hex_f2.Thm_ActuarialValuation_ctAlive_positive
-- name    : ActuarialValuation.ctAlive_positive
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T15:53:28.44898+00:00
-- url     : https://prove2.me/theorems/1cf2948d-1c77-46ee-b346-d10ed5a96f1e
-- title:
--   Continuous two-status Markov survival and semigroup: ctAlive_positive
-- statement:
--   Exponential survival is strictly positive for finite mortality force and elapsed time. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \begin{aligned}\text{Exponential survival is strictly positive for finite mortality} \\ \text{force and elapsed time.}\end{aligned}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 324. Promislow (2015), Fundamentals of Actuarial Mathematics, Chapter 19, sections 19.3–19.6, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Norberg and colleagues, Markov models and Thiele's integral equations for the prospective reserve (1997), https://doi.org/10.1016/S0167-6687(97)00020-6; Buchardt, Møller and Schmidt (2015), https://doi.org/10.1080/03461238.2013.879919. Parent topic: Finite actuarial multi-state generator conservation, continuous-time mortality transition matrices, and an analytically derived absorbing-state prospective reserve equation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.sciencedirect.com/science/article/pii/S0167668797000206

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_f1.hex_51.Def_actuarial_ctAlive

namespace ActuarialValuation

theorem ctAlive_positive (mu t : ℝ) : 0 < ctAlive mu t := by sorry

end ActuarialValuation
