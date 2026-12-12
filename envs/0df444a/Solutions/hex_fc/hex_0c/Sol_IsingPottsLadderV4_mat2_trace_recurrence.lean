-- Prove2me | solution 1 for IsingPottsLadderV4.mat2_trace_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:44:37.509329+00:00
-- url     : https://prove2.me/submissions/4b6c68ef-9d60-4d97-8df6-f12075806607

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (A : Mat2) (n : Nat) :
    mat2Tr (mat2Pow A (n + 2)) =
    mat2Tr A * mat2Tr (mat2Pow A (n + 1)) - mat2Det A * mat2Tr (mat2Pow A n) := by
  simp only [mat2Pow, mat2Mul, mat2Tr, mat2Det]
  grind
