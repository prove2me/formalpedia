-- Prove2me | Theorems.hex_28.hex_ba.Thm_ActuarialValuation_ulNetAmountAtRisk_zero
-- name    : ActuarialValuation.ulNetAmountAtRisk_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:06:28.715881+00:00
-- url     : https://prove2.me/theorems/28ba9cc9-8cf5-4a68-a766-bc277e54a235
-- title:
--   Risk guarantees, surrender payments and reserve strain: ulNetAmountAtRisk_zero
-- statement:
--   A fund above its guaranteed benefit needs no extra mortality risk cover. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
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
import Definitions.hex_5e.hex_2d.Def_actuarial_ulNetAmountAtRisk

namespace ActuarialValuation

theorem ulNetAmountAtRisk_zero (fund guarantee : ℝ) (h : guarantee≤fund) : ulNetAmountAtRisk fund guarantee=0 := by sorry

end ActuarialValuation
