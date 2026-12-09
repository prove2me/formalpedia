-- Prove2me | solution 1 for KoszulWordleCore.sumFinInt_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:10:30.868062+00:00
-- url     : https://prove2.me/submissions/cf322e35-9e09-4ad8-a4a6-daa7611d1ddf

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem solution {m : Nat} (c : Int) (f : Fin m → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by
  induction m with
  | zero => unfold sumFinInt; exact (Int.mul_zero c).symm
  | succ m ih => unfold sumFinInt; rw [ih (fun i => f i.castSucc), Int.mul_add]
