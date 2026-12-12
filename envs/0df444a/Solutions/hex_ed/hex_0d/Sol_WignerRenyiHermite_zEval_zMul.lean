-- Prove2me | solution 1 for WignerRenyiHermite.zEval_zMul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:24:13.735559+00:00
-- url     : https://prove2.me/submissions/777b75c4-1072-4ecc-a67a-712af52c2edb

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (a b : ZPair) : zEval (zMul a b) = zEval a * zEval b := by
  simp only [zEval, zMul]
  push_cast
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega
