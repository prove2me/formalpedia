-- Prove2me | solution 1 for CutRankHarsanyiExt.gauss_legendre_degree_exactness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:02:06.08702+00:00
-- url     : https://prove2.me/submissions/50093e41-9c81-43af-8bcb-98914e2a3cca

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution (N : Nat) :
    N ≤ 2 * ((N + 2) / 2) - 1 := by
  omega
