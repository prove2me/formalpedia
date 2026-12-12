-- Prove2me | solution 1 for WoodallGCD.sumFin_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:47:07.993085+00:00
-- url     : https://prove2.me/submissions/3f2060b9-9933-4c8a-953a-eb3dea117fdd

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → f i ≥ 0) :
    sumFin n f ≥ 0 := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    have := ih (fun i hi => hf i (by omega))
    have := hf k (by omega)
    simp only [sumFin]; omega
