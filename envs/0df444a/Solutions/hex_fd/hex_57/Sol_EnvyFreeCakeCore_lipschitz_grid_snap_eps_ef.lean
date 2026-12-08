-- Prove2me | solution 1 for EnvyFreeCakeCore.lipschitz_grid_snap_eps_ef
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:08:01.921211+00:00
-- url     : https://prove2.me/submissions/5ba3fe00-6650-4a65-bea8-23d674d620da

import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D

open EnvyFreeCakeCore

theorem solution
    (u_own u_other g_own g_other delta E1 E2 eps : Int)
    (hef : u_other - u_own ≤ delta)
    (h1 : u_own - E1 ≤ g_own)
    (h2 : g_other ≤ u_other + E2)
    (hbud : delta + E1 + E2 ≤ eps) :
    g_other - g_own ≤ eps := by
  omega
