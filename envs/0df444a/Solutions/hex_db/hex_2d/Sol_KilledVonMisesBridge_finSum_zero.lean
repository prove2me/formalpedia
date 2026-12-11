-- Prove2me | solution 1 for KilledVonMisesBridge.finSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:06:54.793848+00:00
-- url     : https://prove2.me/submissions/dc12dd71-1a33-495d-96f3-9502fe1571f8

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (N : Nat) : finSum N (fun _ => (0 : Rat)) = 0 := by
  induction N with
  | zero => rfl
  | succ k ih => simp [finSum, ih]; grind
