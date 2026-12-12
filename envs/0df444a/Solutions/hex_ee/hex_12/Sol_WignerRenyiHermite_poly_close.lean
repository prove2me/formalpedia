-- Prove2me | solution 1 for WignerRenyiHermite.poly_close
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:28:25.411229+00:00
-- url     : https://prove2.me/submissions/91b64c03-6e3b-4686-bc81-f50adf2919a3

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_f5.hex_b8.Thm_WignerRenyiHermite_evalPoly_toPoly
import Theorems.hex_c4.hex_ff.Thm_WignerRenyiHermite_mkEnv_ge4

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (x0 x1 x2 x3 : Int) (e1 e2 : PExpr)
    {a b : Int}
    (ha : a = e1.eval (mkEnv x0 x1 x2 x3))
    (hb : b = e2.eval (mkEnv x0 x1 x2 x3))
    (h : toPoly e1 = toPoly e2) : a = b := by
  rw [ha, hb, ← evalPoly_toPoly _ (mkEnv_ge4 x0 x1 x2 x3), ← evalPoly_toPoly _ (mkEnv_ge4 x0 x1 x2 x3), h]
