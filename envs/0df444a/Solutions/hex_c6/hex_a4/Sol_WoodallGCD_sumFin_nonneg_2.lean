-- Prove2me | solution 2 for WoodallGCD.sumFin_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:48:52.61196+00:00
-- url     : https://prove2.me/submissions/181949cc-8aa7-4be0-8675-50183c28800e

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → f i ≥ 0) :
    sumFin n f ≥ 0 := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf k (by omega)
    omega
