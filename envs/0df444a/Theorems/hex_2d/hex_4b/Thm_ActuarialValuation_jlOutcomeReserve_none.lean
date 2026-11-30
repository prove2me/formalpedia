-- Prove2me | Theorems.hex_2d.hex_4b.Thm_ActuarialValuation_jlOutcomeReserve_none
-- name    : ActuarialValuation.jlOutcomeReserve_none
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:06:03.192992+00:00
-- url     : https://prove2.me/theorems/2d4be9ce-40b5-417e-ae1d-b6375c8c6e47
-- title:
--   Outcome-dependent reserves, benefits and death strain: jlOutcomeReserve_none
-- statement:
--   No surviving lives leave the specified terminal reserve. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   D_{s}=B_s+V_s-(V_0+P)(1+i)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 132. Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, multiple life insurance and reserves, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/; S. D. Promislow (2015), Fundamentals of Actuarial Mathematics, multiple-life theory. Parent topic: Independent joint-life outcome probabilities, distinct survivors' reserves, outcome-specific death strain and mortality profit reconciliation with guaranteed reversionary benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Definitions.hex_c5.hex_b3.Def_actuarial_jlOutcomeReserve

namespace ActuarialValuation

theorem jlOutcomeReserve_none (a b c d : ℝ) : jlOutcomeReserve a b c d 3=d := by sorry

end ActuarialValuation
