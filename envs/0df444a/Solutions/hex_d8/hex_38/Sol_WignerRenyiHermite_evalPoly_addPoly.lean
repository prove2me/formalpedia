-- Prove2me | solution 1 for WignerRenyiHermite.evalPoly_addPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:26:33.620082+00:00
-- url     : https://prove2.me/submissions/97d1f80f-e750-4b70-9682-5847148aec49

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC
import Theorems.hex_5e.hex_3c.Thm_WignerRenyiHermite_evalPoly_insertTerm

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (env : Nat → Int) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [addPoly, evalPoly_insertTerm, ih, evalPoly]
    omega
