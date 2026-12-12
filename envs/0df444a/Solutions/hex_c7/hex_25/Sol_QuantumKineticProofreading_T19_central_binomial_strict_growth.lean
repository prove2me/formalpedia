-- Prove2me | solution 1 for QuantumKineticProofreading.T19_central_binomial_strict_growth
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:40:28.824806+00:00
-- url     : https://prove2.me/submissions/ecf67c76-85e6-422e-899c-320df7f9afa6

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution :
    centralBinom 0 < centralBinom 1 ∧
    centralBinom 1 < centralBinom 2 ∧
    centralBinom 2 < centralBinom 3 ∧
    centralBinom 3 < centralBinom 4 ∧
    centralBinom 4 < centralBinom 5 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩
