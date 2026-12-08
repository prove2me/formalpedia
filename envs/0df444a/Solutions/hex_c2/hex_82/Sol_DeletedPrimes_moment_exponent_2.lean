-- Prove2me | solution 2 for DeletedPrimes.moment_exponent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:42.094255+00:00
-- url     : https://prove2.me/submissions/e4b61959-57dc-4f45-915f-e9196a593025

import Definitions.hex_01.hex_f7.Def_DeletedPrimes_Basic
import Definitions.hex_8e.hex_10.Def_DeletedPrimes_RandomDeletions
set_option autoImplicit false
open Real Filter Topology MeasureTheory
open DeletedPrimes
noncomputable section
theorem solution {α b : ℝ} : α - 1 - 2 * b < -1 ↔ α / 2 < b := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
