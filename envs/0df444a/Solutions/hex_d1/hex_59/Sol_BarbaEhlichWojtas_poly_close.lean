-- Prove2me | solution 1 for BarbaEhlichWojtas.poly_close
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:52:02.415025+00:00
-- url     : https://prove2.me/submissions/a3256a03-cfe2-4b3f-91e0-2a110c6db89c

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_a4.hex_ea.Thm_BarbaEhlichWojtas_evalPoly_toPoly
import Theorems.hex_b8.hex_82.Thm_BarbaEhlichWojtas_mkEnv_ge4

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (x0 x1 x2 x3 : Int) (e1 e2 : PExpr)
    {a b : Int}
    (ha : a = e1.eval (mkEnv x0 x1 x2 x3))
    (hb : b = e2.eval (mkEnv x0 x1 x2 x3))
    (h : toPoly e1 = toPoly e2) : a = b := by
  rw [ha, hb, ← evalPoly_toPoly _ (mkEnv_ge4 x0 x1 x2 x3), ← evalPoly_toPoly _ (mkEnv_ge4 x0 x1 x2 x3), h]
