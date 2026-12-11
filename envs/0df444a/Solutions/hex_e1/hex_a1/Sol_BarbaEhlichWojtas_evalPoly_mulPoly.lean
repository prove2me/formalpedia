-- Prove2me | solution 1 for BarbaEhlichWojtas.evalPoly_mulPoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:51:00.257909+00:00
-- url     : https://prove2.me/submissions/95c42ee9-c5e0-4528-86a5-59b35b76afd9

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J
import Theorems.hex_50.hex_7f.Thm_BarbaEhlichWojtas_evalPoly_addPoly
import Theorems.hex_5f.hex_f9.Thm_BarbaEhlichWojtas_evalPoly_scaleTerm

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (env : Nat → Int) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons hd ps ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_scaleTerm, ih, evalPoly, Int.add_mul]
