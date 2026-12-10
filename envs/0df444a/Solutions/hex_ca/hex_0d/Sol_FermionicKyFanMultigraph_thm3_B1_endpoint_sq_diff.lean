-- Prove2me | solution 1 for FermionicKyFanMultigraph.thm3_B1_endpoint_sq_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:38:45.779615+00:00
-- url     : https://prove2.me/submissions/860d1b45-460a-4b3b-96a2-3230c2ffe430

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (L t : Int) :
    (L + 2 * t) * (L + 2 * t) - 4 * (L * L + t * t) = L * (4 * t - 3 * L) := by
  grind
