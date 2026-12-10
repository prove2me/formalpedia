-- Prove2me | solution 1 for FermionicKyFanMultigraph.fermionic_double_contact_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:37:38.947139+00:00
-- url     : https://prove2.me/submissions/fbd959b6-fd40-4112-90cb-c88ce15dcaa2

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (m : Int) :
    (2 * m) * (2 * m - 1) / 2 - 1 = 2 * m * m - m - 1 := by
  have h : (2 * m) * (2 * m - 1) = 2 * (2 * m * m - m) := by grind
  rw [h]
  omega
