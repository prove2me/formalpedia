-- Prove2me | Theorems.hex_3b.hex_6c.Thm_ActuarialValuation_ratExposureSum_zero
-- name    : ActuarialValuation.ratExposureSum_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T09:22:36.325636+00:00
-- url     : https://prove2.me/theorems/3b6c9d8f-ef17-4eb9-9cd6-575554738338
-- title:
--   Exposure, observed claims and indicated pure premiums: ratExposureSum_zero
-- statement:
--   Empty experience has zero earned exposure. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   E_0=0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 1. Actuarial Standards Board, ASOP 53 Estimating Future Costs for Prospective Property/Casualty Risk Transfer and Risk Retention (2017), Section 3.7, https://www.actuarialstandardsboard.org/asops/estimating-future-costs-prospective-propertycasualty-risk-transfer-risk-retention/; Casualty Actuarial Society, Basic Ratemaking presentation (2012), https://www.airc.org.tw/newsfiles/BasicRatemakingI.pdf. Parent topic: General insurance loss-cost pricing, exposure-weighted class relativities and exact pure premium calibration. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuarialstandardsboard.org/asops/estimating-future-costs-prospective-propertycasualty-risk-transfer-risk-retention/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_2a.hex_24.Def_actuarial_ratExposureSum

namespace ActuarialValuation

theorem ratExposureSum_zero (e : ℕ → ℝ) : ratExposureSum e 0 = 0 := by sorry

end ActuarialValuation
