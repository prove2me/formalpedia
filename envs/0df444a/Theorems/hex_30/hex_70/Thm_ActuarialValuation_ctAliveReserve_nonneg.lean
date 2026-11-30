-- Prove2me | Theorems.hex_30.hex_70.Thm_ActuarialValuation_ctAliveReserve_nonneg
-- name    : ActuarialValuation.ctAliveReserve_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T15:58:10.427582+00:00
-- url     : https://prove2.me/theorems/30700be1-87c5-4113-aea6-64c9b1c01a1d
-- title:
--   Prospective reserve, death and running benefits: ctAliveReserve_nonneg
-- statement:
--   Positive benefit intensity, discount force and remaining term yield a nonnegative reserve. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \begin{aligned}\text{Positive benefit intensity, discount force and remaining term} \\ \text{yield a nonnegative reserve.}\end{aligned}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 324. Promislow (2015), Fundamentals of Actuarial Mathematics, Chapter 19, sections 19.3–19.6, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Norberg and colleagues, Markov models and Thiele's integral equations for the prospective reserve (1997), https://doi.org/10.1016/S0167-6687(97)00020-6; Buchardt, Møller and Schmidt (2015), https://doi.org/10.1080/03461238.2013.879919. Parent topic: Finite actuarial multi-state generator conservation, continuous-time mortality transition matrices, and an analytically derived absorbing-state prospective reserve equation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.sciencedirect.com/science/article/pii/S0167668797000206

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_6c.hex_8d.Def_actuarial_ctRiskRate
import Definitions.hex_ab.hex_05.Def_actuarial_ctInsuranceFlow
import Definitions.hex_e9.hex_1f.Def_actuarial_ctAliveReserve

namespace ActuarialValuation

theorem ctAliveReserve_nonneg (delta mu b death maturity t : ℝ) (hr : 0 < ctRiskRate delta mu) (hb : 0 ≤ ctInsuranceFlow b mu death) (ht : t ≤ maturity) : 0 ≤ ctAliveReserve delta mu b death maturity t := by sorry

end ActuarialValuation
