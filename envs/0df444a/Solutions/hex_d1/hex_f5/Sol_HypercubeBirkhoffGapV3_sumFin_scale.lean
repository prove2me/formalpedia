-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.sumFin_scale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:28:17.379416+00:00
-- url     : https://prove2.me/submissions/c52edf9d-4493-4885-8724-46012b988533

import Mathlib
import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (c : Int) (f : Nat → Int) (m : Nat) :
    sumFin (fun i => c * f i) m = c * sumFin f m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => simp only [sumFin, ih]; ring
