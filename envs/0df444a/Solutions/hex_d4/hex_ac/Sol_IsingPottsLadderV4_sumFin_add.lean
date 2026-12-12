-- Prove2me | solution 1 for IsingPottsLadderV4.sumFin_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:41:39.206119+00:00
-- url     : https://prove2.me/submissions/81dc2f7c-b628-4ed9-b8b9-e97f01bf985a

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => f i + g i) m = sumFin f m + sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; omega
