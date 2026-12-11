-- Prove2me | solution 1 for BarbaEhlichWojtas.zEval_zAdd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:47:18.161953+00:00
-- url     : https://prove2.me/submissions/55bb00b7-f603-45db-9e36-10820f937133

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (a b : ZPair) : zEval (zAdd a b) = zEval a + zEval b := by
  simp [zEval, zAdd]; omega
