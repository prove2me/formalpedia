-- Prove2me | Theorems.hex_15.hex_35.Thm_Sublemma_OEIS_oeis_a398220
-- name    : Sublemma.OEIS.oeis_a398220
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:11.282637+00:00
-- url     : https://prove2.me/theorems/15353076-71a8-50ff-852e-43f0c008694d
-- title:
--   Admissibility of sets of large primes
-- statement:
--   If $H$ is a set of $2^n$ primes, each larger than $2^n$, then for every prime $p$ at least one residue modulo $p$ is absent from $H$.
-- source:
--   https://oeis.org/A398220

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace Sublemma.OEIS
theorem oeis_a398220 : ∀ (n : ℕ) (H : Finset ℕ),
    H.card = 2 ^ n → (∀ x ∈ H, Nat.Prime x ∧ 2 ^ n < x) →
    ∀ p : ℕ, Nat.Prime p → ∃ r < p, ∀ x ∈ H, x % p ≠ r := by sorry
end Sublemma.OEIS
