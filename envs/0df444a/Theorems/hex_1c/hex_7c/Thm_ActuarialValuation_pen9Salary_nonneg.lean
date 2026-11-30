-- Prove2me | Theorems.hex_1c.hex_7c.Thm_ActuarialValuation_pen9Salary_nonneg
-- name    : ActuarialValuation.pen9Salary_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:32:23.557706+00:00
-- url     : https://prove2.me/theorems/1c7c007e-ece5-468f-805c-30c97001e58a
-- title:
--   Salary scales, average pay and fractional service: pen9Salary_nonneg
-- statement:
--   Nonnegative pay remains nonnegative when its assumed annual multiplier is nonnegative. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   S_0\ge0,1+g\ge0\implies S_n\ge0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 290. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks, Chapter 9, Pension Mathematics (2009), https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A; IFRS Foundation, IAS 19 Employee Benefits, paragraphs 67–74, https://www.ifrs.org/issued-standards/list-of-standards/ias-19-employee-benefits/; Actuarial Standards Board, Unit Credit Actuarial Cost Method, https://www.actuarialstandardsboard.org/glossary/unit-credit-actuarial-cost-method/. Parent topic: Pension mathematics: salary-scale and final-average benefit accrual, replacement-ratio DC targets, withdrawal/death/service contingent EPVs, PUC versus TUC, and reserve financing. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_02.hex_aa.Def_actuarial_pen9Salary

namespace ActuarialValuation

theorem pen9Salary_nonneg (s growth : ℝ) (n : ℕ) (hs : 0 ≤ s) (hg : 0 ≤ 1+growth) : 0 ≤ pen9Salary s growth n := by sorry

end ActuarialValuation
