-- Prove2me | solution 2 for N4Code.Y5WeightCond_c3one_high_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:23.084419+00:00
-- url     : https://prove2.me/submissions/849e62c4-77cf-4d1e-b7c6-cadbe8399f40

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
theorem solution {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ) :
    Y5WeightCondC3one C 1 w1 w5 w6 ↔ Y5HighCondC3one C w1 w5 w6 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Y5WeightCondC3one; try unfold Y5HighCondC3one; first | tauto | simp_all | grind | aesop)
