-- Prove2me | Theorems.hex_28.hex_e1.Thm_DemandTypeContracts_lemma_B_2
-- name    : DemandTypeContracts.lemma_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:36.877756+00:00
-- url     : https://prove2.me/theorems/28e18457-0d80-53b3-a3df-20776ec2ef46
-- title:
--   Lemma B.2 — ultra separation example
-- statement:
--   Some monotone nonnegative set function on three actions is ultra but neither GSC nor supermodular.
--
--   Differences from the source:
--   - reading: a set function f : 2^[3] → R≥0 → a monotone set function f : 2^[3] → R≥0; reason: the paper focuses on monotone set functions (p. 7) and its witness for Lemma B.2 is monotone; a non-monotone witness can make the p ≥ 0 class conditions hold vacuously
-- source:
--   arXiv:2604.15125v1, Lemma B.2, p. 23

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma B.2, p. 23; the witness is a monotone set function (the
paper's standing focus, p. 7, and its example is monotone). -/
theorem lemma_B_2 :
    ∃ f : Valuation 3, MonotoneValuation f ∧ IsUltra f ∧ ¬ IsGSC f ∧ ¬ IsSupermodular f := by sorry

end DemandTypeContracts
