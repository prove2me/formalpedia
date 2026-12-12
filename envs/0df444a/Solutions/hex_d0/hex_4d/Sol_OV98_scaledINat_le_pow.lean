-- Prove2me | solution 1 for OV98.scaledINat_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:57:13.808841+00:00
-- url     : https://prove2.me/submissions/d09d919b-6c27-4114-958c-1971b0ce444e

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution (n m : Nat) : scaledINat n m ≤ n ^ m := by
  cases m with
  | zero => simp [scaledINat]
  | succ k =>
    simp only [scaledINat]
    exact Nat.sub_le _ _
