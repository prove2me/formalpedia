-- Prove2me | Theorems.hex_45.hex_e1.Thm_ActuarialValuation_jlBothDead_nonneg
-- name    : ActuarialValuation.jlBothDead_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:03:01.908068+00:00
-- url     : https://prove2.me/theorems/45e18f30-e841-409a-ba87-733fe91ccca7
-- title:
--   Independent joint-life outcomes and probabilities: jlBothDead_nonneg
-- statement:
--   Both-dead probability is nonnegative. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   p_{xy}=p_xp_y,\quad p_{x\dagger y}=(1-p_x)p_y
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 132. Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, multiple life insurance and reserves, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/; S. D. Promislow (2015), Fundamentals of Actuarial Mathematics, multiple-life theory. Parent topic: Independent joint-life outcome probabilities, distinct survivors' reserves, outcome-specific death strain and mortality profit reconciliation with guaranteed reversionary benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Definitions.hex_fb.hex_b2.Def_actuarial_jlBothDead

namespace ActuarialValuation

theorem jlBothDead_nonneg (px py : ℝ) (hx : px≤1) (hy : py≤1) : 0≤jlBothDead px py := by sorry

end ActuarialValuation
