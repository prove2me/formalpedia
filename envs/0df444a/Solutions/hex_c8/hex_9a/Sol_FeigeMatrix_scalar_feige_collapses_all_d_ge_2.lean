-- Prove2me | solution 1 for FeigeMatrix.scalar_feige_collapses_all_d_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:29:18.730004+00:00
-- url     : https://prove2.me/submissions/b31486c6-27cb-46c3-802a-f71caa230bb4

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (n d : Nat) (hd : 2 <= d) :
    n + 1 <= n + d - 1 := by
  omega
