-- Prove2me | Theorems.hex_39.hex_19.Thm_ActuarialValuation_trancheAdjustedPension_zero
-- name    : ActuarialValuation.trancheAdjustedPension_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T19:21:58.996151+00:00
-- url     : https://prove2.me/theorems/3919c54d-27bd-44d4-94b6-d146f091a754
-- title:
--   trancheAdjustedPension zero
-- statement:
--   Original derived theorem for UK DB pension valuation. A zero-pension tranche cannot contribute positive pension to the total after applying a separate factor. In the published mission the exact Lean binders and all positivity conditions determine the actuarial model. This proposition is a new derived finite or real-algebraic statement and is not asserted to be a numbered theorem in a pension statute.
--
--   Mathematical relation:
--
--   $$
--   P_i=0\Longrightarrow R_i=0
--   $$
-- source:
--   Original derived result. Separate factor by pension tranche; multi-tranche actuarial equivalence, section 18 eq. (58)-(60). UK DB Retirement Factors Mathematical Framework, controlled version 5.3.0 (13 July 2026), Chapter 18, tranche equations (58)-(60); Dickson, Hardy and Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 9, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/contents/9EAA5D04EA64E67BC84F7555AC82B4D1. Specific Lean statement is a new formal derivation, not a verbatim source theorem. Supporting exact source-page context: UK_DB_Retirement_Factors_Mathematical_Framework_v5_3_0.pdf, Chapter 18, printed page 102, Eq. 58-60.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_64.hex_c3.Def_actuarial_trancheAdjustedPension

namespace ActuarialValuation

theorem trancheAdjustedPension_zero (P A D : ℕ → ℝ) (i : ℕ)
  (h : P i = 0) : trancheAdjustedPension P A D i = 0 := by sorry

end ActuarialValuation
