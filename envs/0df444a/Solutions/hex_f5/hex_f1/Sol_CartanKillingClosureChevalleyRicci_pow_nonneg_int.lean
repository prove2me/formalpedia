-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.pow_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:02:45.713476+00:00
-- url     : https://prove2.me/submissions/3c68adcc-7dda-418e-9601-53cf0fc5f258

import Mathlib.Tactic.Positivity
theorem solution {a : Int} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k := by
  intro k; positivity
