-- Prove2me | solution 1 for BarbaEhlichWojtas.zEval_zOfNat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:47:01.651635+00:00
-- url     : https://prove2.me/submissions/9db31c2b-d586-4a17-a05f-a5afb6248d1d

import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr

theorem solution (n : Nat) : zEval (zOfNat n) = (n : Int) := by
  simp [zEval, zOfNat]
