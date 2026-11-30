-- Prove2me | Theorems.hex_2c.hex_ea.Thm_ActuarialValuation_ctAliveThiele_zero_reserve
-- name    : ActuarialValuation.ctAliveThiele_zero_reserve
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T15:59:07.419393+00:00
-- url     : https://prove2.me/theorems/2ceafdcf-9598-4ed0-86c8-8a1f7949ca20
-- title:
--   Prospective reserve, death and running benefits: ctAliveThiele_zero_reserve
-- statement:
--   Zero prospective reserve has derivative equal to negative instantaneous net outgo. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \begin{aligned}\text{Zero prospective reserve has derivative equal to negative} \\ \text{instantaneous net outgo.}\end{aligned}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 324. Promislow (2015), Fundamentals of Actuarial Mathematics, Chapter 19, sections 19.3–19.6, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Norberg and colleagues, Markov models and Thiele's integral equations for the prospective reserve (1997), https://doi.org/10.1016/S0167-6687(97)00020-6; Buchardt, Møller and Schmidt (2015), https://doi.org/10.1080/03461238.2013.879919. Parent topic: Finite actuarial multi-state generator conservation, continuous-time mortality transition matrices, and an analytically derived absorbing-state prospective reserve equation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.sciencedirect.com/science/article/pii/S0167668797000206

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_ab.hex_05.Def_actuarial_ctInsuranceFlow
import Definitions.hex_21.hex_14.Def_actuarial_ctAliveThiele

namespace ActuarialValuation

theorem ctAliveThiele_zero_reserve (delta mu b death : ℝ) : ctAliveThiele delta mu b death 0=-ctInsuranceFlow b mu death := by sorry

end ActuarialValuation
