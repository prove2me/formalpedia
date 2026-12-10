-- Prove2me | solution 1 for ZNReflectionPositivity.sumFin_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:21:58.862012+00:00
-- url     : https://prove2.me/submissions/05893288-caa0-4c26-b67d-41d236248e7e

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]
