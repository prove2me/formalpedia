-- Prove2me | solution 1 for ApproxNashCore.sumFin_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:12:29.721473+00:00
-- url     : https://prove2.me/submissions/9c642faa-e593-40c6-9f94-219a96b6562e

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem solution {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => unfold sumFin; exact (Int.zero_mul c).symm
  | succ n ih =>
    unfold sumFin
    rw [ih (fun i => f i.castSucc), Int.add_mul]
