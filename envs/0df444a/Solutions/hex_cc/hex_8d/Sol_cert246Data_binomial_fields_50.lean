-- Prove2me | solution 1 for cert246Data.binomial_fields_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:38:50.7535+00:00
-- url     : https://prove2.me/submissions/7446a1d3-82cc-4ecb-aa77-3e809b26fc89

import Definitions.hex_1c.hex_b1.Def_PG246_BinomialData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
theorem solution :
    cert246Data.coeffCheck 50 24 cert246Data.coeffT = true ∧
    ∀ j : ℕ, j ≤ 24 →
      (cert246Data.coeffT / 2 ^ (128 * j)) % 2 ^ 64 = Nat.choose 49 j ∧
      (cert246Data.coeffT / 2 ^ (128 * j + 64)) % 2 ^ 64 = Nat.choose 50 j := by
  refine ⟨Eq.refl true, ?_⟩
  intro j hj
  interval_cases j <;> decide +kernel
