-- Prove2me | Theorems.hex_2a.hex_7e.Thm_ActuarialValuation_pen9ReversionaryAnnuity_monotone
-- name    : ActuarialValuation.pen9ReversionaryAnnuity_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:35:33.098972+00:00
-- url     : https://prove2.me/theorems/2a7e55a0-014b-4318-a130-632a4cb1e47e
-- title:
--   DC accumulation and replacement-ratio annuity funding: pen9ReversionaryAnnuity_monotone
-- statement:
--   Increasing a spouse reversion fraction cannot lower annuity capital cost on a nonnegative contingent annuity basis. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   r_1\le r_2\implies a^*(r_1)\le a^*(r_2)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 290. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks, Chapter 9, Pension Mathematics (2009), https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A; IFRS Foundation, IAS 19 Employee Benefits, paragraphs 67–74, https://www.ifrs.org/issued-standards/list-of-standards/ias-19-employee-benefits/; Actuarial Standards Board, Unit Credit Actuarial Cost Method, https://www.actuarialstandardsboard.org/glossary/unit-credit-actuarial-cost-method/. Parent topic: Pension mathematics: salary-scale and final-average benefit accrual, replacement-ratio DC targets, withdrawal/death/service contingent EPVs, PUC versus TUC, and reserve financing. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6d.hex_a8.Def_actuarial_pen9ReversionaryAnnuity

namespace ActuarialValuation

theorem pen9ReversionaryAnnuity_monotone (member spouse r₁ r₂ : ℝ) (hs : 0 ≤ spouse) (hr : r₁ ≤ r₂) : pen9ReversionaryAnnuity member spouse r₁ ≤ pen9ReversionaryAnnuity member spouse r₂ := by sorry

end ActuarialValuation
