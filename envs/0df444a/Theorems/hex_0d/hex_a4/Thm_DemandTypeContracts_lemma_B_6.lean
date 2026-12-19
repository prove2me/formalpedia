-- Prove2me | Theorems.hex_0d.hex_a4.Thm_DemandTypeContracts_lemma_B_6
-- name    : DemandTypeContracts.lemma_B_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:50.508021+00:00
-- url     : https://prove2.me/theorems/0da47670-aa93-594e-a834-e1369cace4e5
-- title:
--   Lemma B.6 — ultra and supermodular but not GSC
-- statement:
--   Some monotone nonnegative set function on three actions is ultra and supermodular but not GSC.
--
--   Differences from the source:
--   - reading: a set function f : 2^[3] → R≥0 → a monotone set function f : 2^[3] → R≥0; reason: the paper focuses on monotone set functions (p. 7) and its witness for Lemma B.6 is monotone; a non-monotone witness can make the p ≥ 0 class conditions hold vacuously
-- source:
--   arXiv:2604.15125v1, Lemma B.6, p. 25

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma B.6, p. 25; the witness is a monotone set function (the
paper's standing focus, p. 7, and its example is monotone). -/
theorem lemma_B_6 :
    ∃ f : Valuation 3, MonotoneValuation f ∧ IsUltra f ∧ IsSupermodular f ∧ ¬ IsGSC f := by sorry

end DemandTypeContracts
