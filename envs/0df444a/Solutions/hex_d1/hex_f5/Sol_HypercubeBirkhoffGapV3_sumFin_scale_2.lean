-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.sumFin_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:30:06.323894+00:00
-- url     : https://prove2.me/submissions/53ed445a-753f-4fec-ae64-9afe91f6ce3d

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (c : Int) (f : Nat → Int) (m : Nat) :
    sumFin (fun i => c * f i) m = c * sumFin f m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; grind
