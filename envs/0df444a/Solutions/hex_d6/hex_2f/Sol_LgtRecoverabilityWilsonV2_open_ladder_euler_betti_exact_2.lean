-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.open_ladder_euler_betti_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:56:41.599691+00:00
-- url     : https://prove2.me/submissions/94e9ad64-a582-4c1f-a6f0-b52b2602575b

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Lx : Nat) (hLx : 1 ≤ Lx) :
    let V := 2 * (Lx + 1)
    let E := 3 * Lx + 1
    let P := Lx
    E - (V - 1) = P ∧ V - 1 ≤ E := by
  omega
