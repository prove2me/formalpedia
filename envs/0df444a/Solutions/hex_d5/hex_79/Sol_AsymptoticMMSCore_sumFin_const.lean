-- Prove2me | solution 1 for AsymptoticMMSCore.sumFin_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:46:43.516692+00:00
-- url     : https://prove2.me/submissions/0e6a50be-085b-4109-b194-fc36fcd6eca2

import Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75

open AsymptoticMMSCore

theorem solution (n : Nat) (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => unfold sumFin; simp
  | succ n ih =>
    unfold sumFin; dsimp only; rw [ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
