-- Prove2me | solution 1 for Euler1732.fermat_five_not_prime
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:05:28.56232+00:00
-- url     : https://prove2.me/submissions/2fe909ed-72a9-41c5-b3c2-71edf9035764

import Mathlib

/-- Euler (1732): `641` divides the fifth Fermat number `2^32 + 1`, so it is not prime. -/
theorem solution : 641 ∣ Nat.fermatNumber 5 ∧ ¬ (Nat.fermatNumber 5).Prime := by
  refine ⟨by decide, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd 641 (by decide) with h | h
  · omega
  · revert h; decide
