-- Prove2me | solution 2 for ChiralCurvatureRectification.mittag_leffler_tridiagonal_charpoly_all_r
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:34:47.188347+00:00
-- url     : https://prove2.me/submissions/6d6ce752-653b-4819-8c62-fd3a216e693f

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
import Theorems.hex_d5.hex_5d.Thm_ChiralCurvatureRectification_mittag_leffler_bridge_all_n

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (lam : Int) (r : Nat) :
    charPolyB lam r = hPoly lam (r + 1) := by
  cases r with
  | zero => rfl
  | succ k =>
    unfold charPolyB
    have hbridge := mittag_leffler_bridge_all_n lam (k + 1)
    have hq : qPoly lam (k + 2) =
        (lam - 1) * qPoly lam (k + 1) + ((k + 1 : Int) * (k + 1 : Int)) * qPoly lam k := rfl
    rw [hbridge, hq]
    grind
