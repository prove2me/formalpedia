-- Prove2me | Theorems.hex_21.hex_26.Thm_RecoveryStorage3SUM_Tradeoff_ideal_parameter_optimal
-- name    : RecoveryStorage3SUM.Tradeoff.ideal_parameter_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:30:32.140908+00:00
-- url     : https://prove2.me/theorems/21261ee9-8649-568b-9afd-693e637de22f
-- title:
--   Section 1, ideal inverter: query exponent $\le Q$ forces space exponent $\ge 5-2Q$
-- statement:
--   The optimal parameters under an ideal function inverter (Section 1, p.3).
--
--   Section 1 observes that an inverter with the ideal tradeoff $S\cdot T=\tilde O(N)$ would make the space $\tilde O(n^{2-2\varepsilon})$ at the same query time $\tilde O(n^{3/2+\varepsilon})$. With parameters $(\delta,t)$, the query exponent is then $\max(2-\delta,1+\delta+t)$ as in Section 5.1, and the space exponent becomes $2-t$, since the $L$ structures of size $2p/T$ total $\tilde O(n^2/n^t)$.
--
--   For every real $Q$:
--
--   1. if $2-\delta\le Q$ and $1+\delta+t\le Q$, then
--   $$2-t\ \ge\ 5-2Q;$$
--   2. the choice $\delta=2-Q$, $t=2Q-3$ satisfies both constraints, and its space exponent is exactly $5-2Q$.
--
--   With $Q=\tfrac32+\varepsilon$ the optimal choice is $\delta=\tfrac12-\varepsilon$, $t=2\varepsilon$, with space $n^{2-2\varepsilon}$. In terms of the space exponent $\sigma$ the frontier is $\sigma+2Q=5$, i.e. $S\cdot T_{\mathrm{query}}^2=\tilde O(n^5)$. This is the tradeoff that [KKMV26] conjectured to be optimal.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 1 ('an ideal inverter would improve our space to O~(n^{2-2eps}) at the same query time O~(n^{3/2+eps}), which is the tradeoff that [KKMV26] conjectured to be optimal'), p.3, with the time analysis of Section 5.1, p.14

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 1, p.3, ideal-inverter tradeoff: with an ideal inverter (space `N/T`) the algorithm
with parameters `(δ, t)` has query exponent `max(2 - δ, 1 + δ + t)` and space exponent `2 - t`.
For any target query exponent `Q`, every `(δ, t)` meeting it has space exponent at least
`5 - 2Q`, attained by `δ = 2 - Q`, `t = 2Q - 3`. With `Q = 3/2 + ε` this is space `n^{2-2ε}` at
query time `n^{3/2+ε}`, i.e. the tradeoff `S · T² = n⁵` that [KKMV26] conjectured optimal. -/
theorem ideal_parameter_optimal (Q : ℝ) :
    (∀ δ t : ℝ, 2 - δ ≤ Q → 1 + δ + t ≤ Q → 5 - 2 * Q ≤ 2 - t) ∧
      (2 - (2 - Q) ≤ Q ∧ 1 + (2 - Q) + (2 * Q - 3) ≤ Q ∧ 2 - (2 * Q - 3) = 5 - 2 * Q) := by sorry

end RecoveryStorage3SUM.Tradeoff
