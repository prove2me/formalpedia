-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm10_petz_weights_positivity_interval
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:02:17.350128+00:00
-- url     : https://prove2.me/submissions/7c29302e-fb32-4465-a412-b7eb942ce725

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (p q : Int)
    (hlo : -q ≤ 2 * p) (hhi : 2 * p ≤ 0) :
    q - 2 * p ≥ q ∧ q + 2 * p ≥ 0 ∧ (2 * p = -q → q + 2 * p = 0) := by
  refine ⟨by omega, by omega, fun h => by omega⟩
