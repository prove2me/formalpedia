-- Prove2me | Theorems.hex_0a.hex_5b.Thm_ActuarialValuation_jlExpectedStrain_constant
-- name    : ActuarialValuation.jlExpectedStrain_constant
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:07:54.728035+00:00
-- url     : https://prove2.me/theorems/0a5b793d-4688-4f68-8b5b-fb9a6bfa70c0
-- title:
--   Outcome-dependent reserves, benefits and death strain: jlExpectedStrain_constant
-- statement:
--   Identical four-state outcomes give identical expected strain. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_da.hex_3b.Def_actuarial_jlStateStrain
import Definitions.hex_49.hex_97.Def_actuarial_jlExpectedStrain

namespace ActuarialValuation

theorem jlExpectedStrain_constant (px py benefit reserve available : ℝ) : jlExpectedStrain px py (fun _ => benefit) (fun _ => reserve) available=jlStateStrain benefit reserve available := by sorry

end ActuarialValuation
