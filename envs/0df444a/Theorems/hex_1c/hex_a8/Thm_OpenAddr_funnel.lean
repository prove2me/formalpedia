-- Prove2me | Theorems.hex_1c.hex_a8.Thm_OpenAddr_funnel
-- name    : OpenAddr.funnel
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T23:26:02.376857+00:00
-- url     : https://prove2.me/theorems/1ca88cb1-78d5-5e3d-9af5-c568fd67118e
-- title:
--   Funnel hashing
-- statement:
--   **Funnel hashing** (FKK Theorem 2, expectation bounds, explicit form). For `δ = 2⁻ᵃ` and `n ≥ 2^(64 a + 64)` (i.e. `δ ≥ n^(-1/64)` up to the additive `64`), some *greedy* open-addressing scheme performs `n - ⌊δ n⌋` insertions into `n` slots with worst-case expected probe complexity at most `64 (a + 1)²` and amortized expected probe complexity at most `64 (a + 1)`. (Uniform probing has worst-case expected probe complexity about `2ᵃ`, so the worst-case clause is nontrivial for `a ≥ 18`.)
-- source:
--   Farach-Colton–Krapivin–Kuszmaul, FOCS 2024, https://arxiv.org/abs/2501.02305

import Mathlib
import Definitions.hex_a1.hex_cb.Def_OpenAddr

namespace OpenAddr

/-- **Funnel hashing** (FKK Theorem 2, expectation bounds, explicit form). For `δ = 2⁻ᵃ`
and `n ≥ 2^(64 a + 64)` (i.e. `δ ≥ n^(-1/64)` up to the additive `64`), some *greedy*
open-addressing scheme performs `n - ⌊δ n⌋` insertions into `n` slots with worst-case
expected probe complexity at most `64 (a + 1)²` and amortized expected probe complexity at
most `64 (a + 1)`. (Uniform probing has worst-case expected probe complexity about `2ᵃ`, so
the worst-case clause is nontrivial for `a ≥ 18`.) -/
theorem funnel (n a : ℕ) (ha : 1 ≤ a) (hn : 2 ^ (64 * a + 64) ≤ n) :
    ∃ (H : ℕ) (S : Scheme n H), S.Valid (numIns n a) ∧ S.Greedy ∧
      ∑ t ∈ Finset.range (numIns n a), S.expY t ≤ 64 * ((a : ℝ) + 1) * numIns n a ∧
      ∀ t < numIns n a, S.expY t ≤ 64 * ((a : ℝ) + 1) ^ 2 := by
  sorry

end OpenAddr
