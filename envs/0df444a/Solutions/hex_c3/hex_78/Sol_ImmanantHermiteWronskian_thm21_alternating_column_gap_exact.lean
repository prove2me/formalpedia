-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm21_alternating_column_gap_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:37:26.360158+00:00
-- url     : https://prove2.me/submissions/674b4f63-71af-461d-82b8-5395c0991c40

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (cols : List Nat) :
    (listSum cols : Int) - altSignedSum cols = 2 * (evenPosSum cols : Int) := by
  match cols with
  | [] =>
    dsimp [listSum, altSignedSum, evenPosSum]
  | [x] =>
    dsimp [listSum, altSignedSum, evenPosSum]
    omega
  | x :: y :: rest =>
    dsimp [listSum, altSignedSum, evenPosSum]
    have ih := solution rest
    omega
