-- Prove2me | solution 1 for PolytopeXCCore.sumFin_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:35:37.054003+00:00
-- url     : https://prove2.me/submissions/fd4ddced-0e22-4362-aa45-7ce241f6250f

import Definitions.hex_7e.hex_81.Def_PolytopeXCCore_91XS5S

open PolytopeXCCore

theorem solution {r : Nat} (f : Fin r → Int) (h : ∀ k, f k = 0) : sumFin f = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold sumFin
    rw [ih (fun k => f k.castSucc) (fun k => h k.castSucc), h (Fin.last r)]
    omega
