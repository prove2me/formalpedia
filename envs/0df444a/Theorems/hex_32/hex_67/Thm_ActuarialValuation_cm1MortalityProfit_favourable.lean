-- Prove2me | Theorems.hex_32.hex_67.Thm_ActuarialValuation_cm1MortalityProfit_favourable
-- name    : ActuarialValuation.cm1MortalityProfit_favourable
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:58:34.280675+00:00
-- url     : https://prove2.me/theorems/32670206-c9e7-44da-a904-99e90fe2c0d7
-- title:
--   Prospective reserve and mortality profit: cm1MortalityProfit_favourable
-- statement:
--   With positive death strain, fewer actual deaths than expected produce favourable mortality profit. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   a\le e,\ DSAR\ge0\Longrightarrow M\ge0
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 9. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 4, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters (2009), chapters 7 and 11, Emerging costs for traditional life insurance, https://doi.org/10.1017/CBO9780511800146.012; CM1_new_formula.pdf (user study notes), pages 8–11. Parent topic: CM1 prospective/retrospective life reserves, financial profit signatures, projected cashflow models, unit-linked non-unit zeroisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6b.hex_7c.Def_actuarial_cm1MortalityProfit

namespace ActuarialValuation

theorem cm1MortalityProfit_favourable (e a S : ℝ) (h : a ≤ e) (hS : 0 ≤ S) : 0 ≤ cm1MortalityProfit e a S := by sorry

end ActuarialValuation
