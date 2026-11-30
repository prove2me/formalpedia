-- Prove2me | Theorems.hex_17.hex_94.Thm_ActuarialValuation_ulDeathBenefit_equal_fund
-- name    : ActuarialValuation.ulDeathBenefit_equal_fund
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:06:01.937478+00:00
-- url     : https://prove2.me/theorems/1794246c-53af-4046-8fda-e0fff23ea922
-- title:
--   Risk guarantees, surrender payments and reserve strain: ulDeathBenefit_equal_fund
-- statement:
--   Above the guarantee, the company pays only the unit account. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   B_t^{\text{death}}=\max(F_t,G_t),\quad R_t=(G_t-F_t)^+
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 16. FCA, Unit-linked pensions and savings price and value practices, https://www.fca.org.uk/publications/multi-firm-reviews/unit-linked-pensions-and-savings-multi-firm-review-consumer-duty-price-and-value-practices; FCA TR16/2 Fair treatment of long-standing customers, https://www.fca.org.uk/your-fca/documents/thematic-reviews/tr16-02. Parent topic: Allocated premium, offer and bid unit prices, cost of allocation spread, fund charges, net amount at risk, policy expenses and discounted expected non-unit profit. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.fca.org.uk/your-fca/documents/thematic-reviews/tr16-02

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_d4.hex_08.Def_actuarial_ulDeathBenefit

namespace ActuarialValuation

theorem ulDeathBenefit_equal_fund (fund guarantee : ℝ) (h : guarantee≤fund) : ulDeathBenefit fund guarantee=fund := by sorry

end ActuarialValuation
