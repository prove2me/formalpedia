-- Prove2me | Theorems.hex_25.hex_d5.Thm_OpenAddr_worst_case_lb
-- name    : OpenAddr.worst_case_lb
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T23:26:00.594728+00:00
-- url     : https://prove2.me/theorems/25d57ddd-fcb6-519f-ba44-a02451390d34
-- title:
--   Worst-case lower bound $\Omega(\log \delta^{-1})$ for open addressing
-- statement:
--   **Worst-case expected probe complexity lower bound** (FKK Theorem 5, explicit form). In any open-addressing scheme without reordering (greedy or not) that performs `n - n / 2ᵃ` insertions into `n` slots (load factor `1 - δ`, `δ = 2⁻ᵃ`), if every insertion has expected probe complexity at most `c`, then `c ≥ (⌊a / 3⌋ - 1) / 32`.
-- source:
--   Farach-Colton–Krapivin–Kuszmaul, FOCS 2024, https://arxiv.org/abs/2501.02305

import Mathlib
import Definitions.hex_a1.hex_cb.Def_OpenAddr

namespace OpenAddr

/-- **Worst-case expected probe complexity lower bound** (FKK Theorem 5, explicit form).
In any open-addressing scheme without reordering (greedy or not) that performs
`n - n / 2ᵃ` insertions into `n` slots (load factor `1 - δ`, `δ = 2⁻ᵃ`), if every insertion
has expected probe complexity at most `c`, then `c ≥ (⌊a / 3⌋ - 1) / 32`. -/
theorem worst_case_lb (n H a : ℕ) (S : Scheme n H) (hn : 0 < n) (ha : 1 ≤ a) (hdiv : 2 ^ a ∣ n)
    (hvalid : S.Valid (numIns n a)) (c : ℝ)
    (hc : ∀ t < numIns n a, S.expY t ≤ c) :
    (((a / 3 : ℕ) : ℝ) - 1) / 32 ≤ c := by
  sorry

end OpenAddr
