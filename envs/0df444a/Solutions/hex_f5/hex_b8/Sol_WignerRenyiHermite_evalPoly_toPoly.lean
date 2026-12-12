-- Prove2me | solution 1 for WignerRenyiHermite.evalPoly_toPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:27:57.396797+00:00
-- url     : https://prove2.me/submissions/41643bc0-c400-417d-9476-204b18415a19

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_d8.hex_38.Thm_WignerRenyiHermite_evalPoly_addPoly
import Theorems.hex_74.hex_18.Thm_WignerRenyiHermite_evalPoly_mulPoly
import Theorems.hex_b6.hex_c0.Thm_WignerRenyiHermite_evalPoly_negPoly
import Theorems.hex_36.hex_75.Thm_WignerRenyiHermite_evalPoly_powPoly
import Theorems.hex_4d.hex_67.Thm_WignerRenyiHermite_zEval_of_zIsZero
import Theorems.hex_0b.hex_09.Thm_WignerRenyiHermite_zEval_zOfInt
import Theorems.hex_3e.hex_65.Thm_WignerRenyiHermite_zEval_zOfNat

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (env : Nat → Int) (h3 : ∀ i ≥ 4, env i = env 3) (e : PExpr) :
    evalPoly env (toPoly e) = e.eval env := by
  induction e with
  | const c =>
    simp only [toPoly, PExpr.eval]
    split
    · rename_i hzero
      have hc : c = 0 := by
        have h1 := zEval_of_zIsZero hzero
        rw [zEval_zOfInt] at h1; exact h1
      simp [evalPoly, hc]
    · simp [evalPoly, evalMon, monOne, zEval_zOfInt]
  | var i =>
    cases i with
    | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
    | succ i1 =>
      cases i1 with
      | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
      | succ i2 =>
        cases i2 with
        | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
        | succ i3 =>
          cases i3 with
          | zero => simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one]
          | succ i4 =>
            have hi' := h3 (i4 + 4) (by omega)
            simp [toPoly, evalPoly, evalMon, monVar, zEval_zOfNat, PExpr.eval, Int.pow_one, hi']
  | add a b iha ihb => simp [toPoly, PExpr.eval, evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
    simp [toPoly, PExpr.eval, evalPoly_addPoly, evalPoly_negPoly, iha, ihb]
    omega
  | neg a iha => simp [toPoly, PExpr.eval, evalPoly_negPoly, iha]
  | mul a b iha ihb => simp [toPoly, PExpr.eval, evalPoly_mulPoly, iha, ihb]
  | pow a n iha => simp [toPoly, PExpr.eval, evalPoly_powPoly, iha]
