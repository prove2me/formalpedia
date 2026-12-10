-- Prove2me | solution 1 for FermionicKyFanMultigraph.fermionic_poly_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:40:27.039222+00:00
-- url     : https://prove2.me/submissions/84ff119b-75cd-460b-bd33-bac1254612a1

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (a lam : Int) :
    4 * lam * lam * lam - 8 * a * lam * lam - (24 * a - 3) * lam + (18 * a - 9)
    = 4 * (lam - 1) * (lam * lam - (2 * a - 1) * lam - 8 * a) + (7 * lam - 14 * a - 9) := by
  grind
