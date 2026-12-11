-- Prove2me | solution 1 for FeigeMatrix.rank1_collapse_when_d_ge_n_plus_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:29:35.330818+00:00
-- url     : https://prove2.me/submissions/7c162c7d-9047-44a4-8ce6-2df590a87314

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (n d : Nat) (h : n + 1 <= d) :
    0 = (n + 1) - d := by
  omega
