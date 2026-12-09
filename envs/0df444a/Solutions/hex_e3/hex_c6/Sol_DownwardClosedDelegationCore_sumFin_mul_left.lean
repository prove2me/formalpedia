-- Prove2me | solution 1 for DownwardClosedDelegationCore.sumFin_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:01:04.46866+00:00
-- url     : https://prove2.me/submissions/25f6a280-f2a6-4f7d-9b2a-6c051703d088

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => unfold sumFin; exact (Int.mul_zero c).symm
  | succ n ih => unfold sumFin; rw [ih (fun i => f i.castSucc), Int.mul_add]
