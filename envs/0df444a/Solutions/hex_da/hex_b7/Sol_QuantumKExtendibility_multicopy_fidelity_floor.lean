-- Prove2me | solution 1 for QuantumKExtendibility.multicopy_fidelity_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:30:48.66058+00:00
-- url     : https://prove2.me/submissions/afb86f28-c428-4685-8829-528ba31af516

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (k P0n Dn : Int) (hk : 1 ≤ k) (hP : 0 ≤ P0n) :
    Dn ≤ (k - 1) * P0n + Dn := by
  have h0 : 0 ≤ (k - 1) * P0n := Int.mul_nonneg (by omega) hP
  omega
