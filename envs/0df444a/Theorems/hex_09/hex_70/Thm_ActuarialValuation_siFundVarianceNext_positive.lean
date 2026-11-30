-- Prove2me | Theorems.hex_09.hex_70.Thm_ActuarialValuation_siFundVarianceNext_positive
-- name    : ActuarialValuation.siFundVarianceNext_positive
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:10:52.97557+00:00
-- url     : https://prove2.me/theorems/09706ee0-0377-44be-bc44-72438e15666c
-- title:
--   Regular contributions and fund first/second-moment recursions: siFundVarianceNext_positive
-- statement:
--   Positive investment gross factors and valid prior moments preserve fund variance. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   A_{n+1}=(A_n+c)G_{n+1},\quad m_{n+1}=(m_n+c)\bar G
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 13. S. David Promislow, Fundamentals of Actuarial Mathematics (2015), Chapters on stochastic rates and annuity accumulation; Shreve (2004), Stochastic Calculus for Finance I, Chapter 1, https://link.springer.com/book/10.1007/978-0-387-22527-2. Parent topic: Finite-scenario expectation and variance; fixed random rate versus independent annual rates, product sample space and fund contribution moments. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://link.springer.com/book/10.1007/978-0-387-22527-2

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Definitions.hex_f5.hex_51.Def_actuarial_siFundVarianceNext

namespace ActuarialValuation

theorem siFundVarianceNext_positive (v m c gross q : ℝ) (hv : m^2≤v) (hq : gross^2≤q) (hm : 0≤gross) : 0≤siFundVarianceNext v m c gross q := by sorry

end ActuarialValuation
