-- Prove2me | Theorems.hex_06.hex_23.Thm_ActuarialValuation_cm1MortalityProfit_expected
-- name    : ActuarialValuation.cm1MortalityProfit_expected
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T21:58:23.097311+00:00
-- url     : https://prove2.me/theorems/06231332-f919-4d8f-b4bd-8d4f0bfe9538
-- title:
--   Prospective reserve and mortality profit: cm1MortalityProfit_expected
-- statement:
--   Matching actual deaths to expected deaths produces zero mortality profit in this simple strain model. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   d_{\rm actual}=d_{\rm expected}\Longrightarrow M=0
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 9. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 4, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters (2009), chapters 7 and 11, Emerging costs for traditional life insurance, https://doi.org/10.1017/CBO9780511800146.012; CM1_new_formula.pdf (user study notes), pages 8–11. Parent topic: CM1 prospective/retrospective life reserves, financial profit signatures, projected cashflow models, unit-linked non-unit zeroisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6b.hex_7c.Def_actuarial_cm1MortalityProfit

namespace ActuarialValuation

theorem cm1MortalityProfit_expected (e a S : ℝ) (h : a=e) : cm1MortalityProfit e a S = 0 := by sorry

end ActuarialValuation
