-- Prove2me | solution 2 for WignerRenyiHermite.mkEnv_ge4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:28:14.010387+00:00
-- url     : https://prove2.me/submissions/40ee729f-0ea8-4845-8174-c3b5e115cb93

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (x0 x1 x2 x3 : Int) (i : Nat) (hi : i ≥ 4) : mkEnv x0 x1 x2 x3 i = mkEnv x0 x1 x2 x3 3 := by
  match i with
  | 0 | 1 | 2 | 3 => omega
  | k + 4 => rfl
