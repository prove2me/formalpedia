-- Prove2me | Theorems.hex_25.hex_9f.Thm_ActuarialValuation_ulCredited_cap
-- name    : ActuarialValuation.ulCredited_cap
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T11:35:18.818148+00:00
-- url     : https://prove2.me/theorems/259fe4c0-647d-4875-818d-c428ee6706d3
-- title:
--   Monthly account premium expenses and insurance charges: ulCredited_cap
-- statement:
--   When the contractual floor does not exceed the cap, credited interest cannot exceed the cap.
--
--   Mathematical relation:
--
--   $$
--   ulCredited\_cap
--   $$
--   Original derived theorem target; the Lean statement gives the exact conditions and result.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 13 and 20, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.wiley-vch.de/en?isbn=9780471392903&option=com_eshop&title=Investment+Guarantees&view=product. The proposed model is rooted in Promislow chapter 13 and 20. The target Lean identity is an original derivation, not a verbatim published result. Published source page 201 concerns universal-life account valuation; this item is an original formal derived statement.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a2.hex_d7.Def_actuarial_ulCreditedRate

namespace ActuarialValuation

theorem ulCredited_cap (market participation floor cap : ℝ) (h : floor≤cap) : ulCreditedRate market participation floor cap ≤ cap := by sorry

end ActuarialValuation
