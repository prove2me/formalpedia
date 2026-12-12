-- Prove2me | solution 1 for MMSAuditStability.evalHom_replicate_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:29:22.969533+00:00
-- url     : https://prove2.me/submissions/08775422-1f05-49a4-a08f-5b4848737f16

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (x y : Int) (n : Nat) :
    evalHom x y (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change 0 * (y ^ (List.replicate m 0).length) + x * evalHom x y (List.replicate m 0) = 0
    rw [Int.zero_mul, ih, Int.mul_zero]; rfl
