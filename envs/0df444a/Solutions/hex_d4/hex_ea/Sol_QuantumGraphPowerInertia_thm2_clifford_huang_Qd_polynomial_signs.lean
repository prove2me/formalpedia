-- Prove2me | solution 1 for QuantumGraphPowerInertia.thm2_clifford_huang_Qd_polynomial_signs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:34:09.93197+00:00
-- url     : https://prove2.me/submissions/4a937cc2-3306-462f-bfb4-53dfb784351c

import Definitions.hex_fa.hex_5c.Def_QuantumGraphPowerInertiaCore_954B6R

open QuantumGraphPowerInertia

theorem solution (d : Int) (hd : d ≥ 3) :
    ((d - 1) + 1 - 2 - d = -2) ∧
    (4 < 16 * (d - 1)) ∧
    (2 * (d - 1) > 0) := by
  refine ⟨by omega, by omega, by omega⟩
