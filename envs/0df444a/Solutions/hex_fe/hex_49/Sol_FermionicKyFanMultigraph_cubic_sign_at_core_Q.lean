-- Prove2me | solution 1 for FermionicKyFanMultigraph.cubic_sign_at_core_Q
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:43:09.203449+00:00
-- url     : https://prove2.me/submissions/55214bd2-f930-403c-966f-da99501d908a

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (r a : Int) :
    let z := r * (r * a + r - 1)
    8 * z * z * z
    - 8 * (a * r * r + r * r - 2 * r) * z * z
    + (6 * r * r * r * r - 12 * r * r * r + 6 * r * r - 8 * a * r * r * r * r - 8 * a * r * r * r) * z
    + 2 * (5 * a * r * r * r * r * r * r - 6 * a * r * r * r * r * r + a * r * r * r * r
           - 4 * r * r * r * r * r * r + 7 * r * r * r * r * r - 2 * r * r * r * r - r * r * r)
    = - 2 * (r * r * r * r) * (2 * a * r - r + 1) * (2 * a * r - r + 1) := by
  grind
