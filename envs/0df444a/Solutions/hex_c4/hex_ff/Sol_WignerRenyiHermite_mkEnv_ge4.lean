-- Prove2me | solution 1 for WignerRenyiHermite.mkEnv_ge4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:24:39.084971+00:00
-- url     : https://prove2.me/submissions/5b5ac8d2-5d93-402d-9a49-5f8677f1f526

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (x0 x1 x2 x3 : Int) (i : Nat) (hi : i ≥ 4) : mkEnv x0 x1 x2 x3 i = mkEnv x0 x1 x2 x3 3 := by
  match i, hi with
  | n+4, _ => rfl
