-- Prove2me | solution 1 for MMSAuditStability.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:25:29.453703+00:00
-- url     : https://prove2.me/submissions/7b6a1cbd-5c21-464e-9bae-3709d62de58b

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (z : Int) (hz : 0 ≤ z) (n : Nat) : 0 ≤ z ^ n := by
  induction n with
  | zero => rw [Int.pow_zero]; omega
  | succ m ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hz
