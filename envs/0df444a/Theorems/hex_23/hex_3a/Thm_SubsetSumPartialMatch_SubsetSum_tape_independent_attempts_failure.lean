-- Prove2me | Theorems.hex_23.hex_3a.Thm_SubsetSumPartialMatch_SubsetSum_tape_independent_attempts_failure
-- name    : SubsetSumPartialMatch.SubsetSum.tape_independent_attempts_failure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:58:26.78046+00:00
-- url     : https://prove2.me/theorems/233a026c-9f22-5fe6-a07f-25f479352b8b
-- title:
--   Independent attempts: all $m$ fail with probability at most $(1-\delta)^m$
-- statement:
--   Consider $m$ attempts, where attempt $j<m$ reads its own block of $2u$ bits of the random tape, at positions $o+2uj,\dots,o+2uj+2u-1$, decodes it as a hash $(\alpha_j,\beta_j)\in\{0,\dots,2^u-1\}^2$, and fails on an event $F_j(\alpha_j,\beta_j)$. If for every $j$
--   $$\Pr_{\alpha,\beta}[F_j(\alpha,\beta)]\le1-\delta\qquad(\alpha,\beta\text{ independent uniform in }\mathbb Z_{2^u}),$$
--   then
--   $$\Pr_\omega[\text{all } m \text{ attempts fail}]\le(1-\delta)^m.$$
--
--   This is the independence step at the end of the proof of Theorem 2.2: repeated attempts on fresh coins drive the failure probability down exponentially.
--
--   **Formalization Note** The bound is stated in `ℝ≥0∞` as `ENNReal.ofReal ((1 - δ)^m)`.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Theorem 2.2, p. 14 (Putting things together: h drawn uniformly from H_p as on p. 11; n² independent attempts per layer, failure probability (1-1/(2n))^{n²}, exponentially small).

import Mathlib
import Definitions.hex_0d.hex_a7.Def_SubsetSumPartialMatch_SubsetSum_RAM
import Definitions.hex_97.hex_9b.Def_SubsetSumPartialMatch_SubsetSum_Hash
import Definitions.hex_02.hex_2a.Def_SubsetSumPartialMatch_SubsetSum_TapeBits

namespace SubsetSumPartialMatch.SubsetSum

/-- Independent attempts (Theorem 2.2, p. 14). Attempt `j < m` reads its own block of `2u` tape
bits, at positions `off + 2u j, …`, decodes them as a hash `(α, β) ∈ [0, 2^u)²`, and fails on the
event `F_j α β`. If each attempt fails with probability at most `1 - δ` under uniform `(α, β)`,
then all `m` attempts fail with probability at most `(1 - δ)^m`. -/
theorem tape_independent_attempts_failure (u m off : ℕ) (F : Fin m → ℕ → ℕ → Prop) (δ : ℝ)
    (hF : ∀ j, hashProb (2 ^ u) (F j) ≤ 1 - δ) :
    tapeMeasure {ω | ∀ j : Fin m, F j (decodeAlpha (tapeBlock ω off (2 * u) j))
        (decodeBeta (tapeBlock ω off (2 * u) j))} ≤ ENNReal.ofReal ((1 - δ) ^ m) := by sorry

end SubsetSumPartialMatch.SubsetSum
