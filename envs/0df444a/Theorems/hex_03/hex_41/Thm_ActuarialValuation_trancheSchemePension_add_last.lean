-- Prove2me | Theorems.hex_03.hex_41.Thm_ActuarialValuation_trancheSchemePension_add_last
-- name    : ActuarialValuation.trancheSchemePension_add_last
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-09T19:23:31.530982+00:00
-- url     : https://prove2.me/theorems/0341527f-663d-40e4-9d79-cd2ece48dfd2
-- title:
--   trancheSchemePension add last
-- statement:
--   Original derived theorem for UK DB pension valuation. Adding one independent pension tranche changes the payable pension by precisely that tranche's adjusted pension. In the published mission the exact Lean binders and all positivity conditions determine the actuarial model. This proposition is a new derived finite or real-algebraic statement and is not asserted to be a numbered theorem in a pension statute.
--
--   Mathematical relation:
--
--   $$
--   P_{\rm total}(n+1)=P_{\rm total}(n)+R_n
--   $$
-- source:
--   Original derived result. Separate factor by pension tranche; multi-tranche actuarial equivalence, section 18 eq. (58)-(60). UK DB Retirement Factors Mathematical Framework, controlled version 5.3.0 (13 July 2026), Chapter 18, tranche equations (58)-(60); Dickson, Hardy and Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 9, https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/contents/9EAA5D04EA64E67BC84F7555AC82B4D1. Specific Lean statement is a new formal derivation, not a verbatim source theorem. Supporting exact source-page context: UK_DB_Retirement_Factors_Mathematical_Framework_v5_3_0.pdf, Chapter 18, printed page 102, Eq. 58-60.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_64.hex_c3.Def_actuarial_trancheAdjustedPension
import Definitions.hex_bd.hex_ec.Def_actuarial_trancheSchemePension

namespace ActuarialValuation

theorem trancheSchemePension_add_last (P A D : ℕ → ℝ) (n : ℕ) :
  trancheSchemePension P A D (n+1) =
    trancheSchemePension P A D n + trancheAdjustedPension P A D n := by sorry

end ActuarialValuation
