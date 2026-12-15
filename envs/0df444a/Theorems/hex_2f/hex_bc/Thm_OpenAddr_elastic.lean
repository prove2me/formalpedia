-- Prove2me | Theorems.hex_2f.hex_bc.Thm_OpenAddr_elastic
-- name    : OpenAddr.elastic
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T23:26:01.649182+00:00
-- url     : https://prove2.me/theorems/2fbc3fc7-c6db-5ab8-a036-1cff73f69972
-- title:
--   Elastic hashing
-- statement:
--   **Elastic hashing** (FKK Theorem 1, probe-complexity bounds, explicit form). For `δ = 2⁻ᵃ` and `n ≥ 2^(a+64)` (i.e. `δ n ≥ 2^64`), some open-addressing scheme without reordering performs `n - ⌊δ n⌋` insertions into `n` slots with amortized expected probe complexity at most `2^64` and worst-case expected probe complexity at most `2^64 (a + 1)`. (The constant is generous: uniform probing already meets the worst-case clause for `a ≤ 70`; the content is the asymptotic regime.)
-- source:
--   Farach-Colton–Krapivin–Kuszmaul, FOCS 2024, https://arxiv.org/abs/2501.02305

import Mathlib
import Definitions.hex_a1.hex_cb.Def_OpenAddr

namespace OpenAddr

/-- **Elastic hashing** (FKK Theorem 1, probe-complexity bounds, explicit form). For
`δ = 2⁻ᵃ` and `n ≥ 2^(a+64)` (i.e. `δ n ≥ 2^64`), some open-addressing scheme without
reordering performs `n - ⌊δ n⌋` insertions into `n` slots with amortized expected probe
complexity at most `2^64` and worst-case expected probe complexity at most `2^64 (a + 1)`. (The constant is generous: uniform probing already meets
the worst-case clause for `a ≤ 70`; the content is the asymptotic regime.) -/
theorem elastic (n a : ℕ) (ha : 1 ≤ a) (hn : 2 ^ (a + 64) ≤ n) :
    ∃ (H : ℕ) (S : Scheme n H), S.Valid (numIns n a) ∧
      ∑ t ∈ Finset.range (numIns n a), S.expY t ≤ 2 ^ 64 * (numIns n a : ℝ) ∧
      ∀ t < numIns n a, S.expY t ≤ 2 ^ 64 * ((a : ℝ) + 1) := by
  sorry

end OpenAddr
