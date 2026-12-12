-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.pow_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:18:42.802507+00:00
-- url     : https://prove2.me/submissions/6c687ed9-61cc-428f-b1fe-5b09cabbd799

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution {a : Int} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := solution ha k
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih ha
