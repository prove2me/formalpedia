-- Prove2me | solution 2 for N4Code.even_sub_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:04:13.735594+00:00
-- url     : https://prove2.me/submissions/00d02d0c-9dc0-401e-966a-422efe86b1c0

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
theorem solution {n : ℕ} (hn : 2 ≤ n) : Even (n - 2) ↔ Even n := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Even; first | tauto | simp_all | grind | aesop)
