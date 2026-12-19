-- Prove2me | Theorems.hex_33.hex_0e.Thm_AbcLean_Goal_abc_explicit
-- name    : AbcLean.Goal.abc_explicit
-- status  : Open
-- author  : @pageman
-- created : 2026-12-19T13:02:18.08757+00:00
-- url     : https://prove2.me/theorems/330e0a10-6550-5d61-84f6-4a3bbb398eb9
-- title:
--   The $abc$ conjecture with an explicit constant
-- statement:
--   The **`abc` conjecture with an explicit constant**, in the form given by the release, fixes the constant of the `abc` inequality in terms of the exponent.
--
--   Let `n` be a natural number, and let `a`, `b` and `c` be positive integers satisfying `a + b = c` and `\gcd(a,b)=1`. Write `\operatorname{rad}(m) = \prod_{p \mid m} p` for the radical of a positive integer `m`. Then
--
--   $$
--   c \;\le\; \exp\!\left(2^{\,2^{\,12n+89}}\right) \cdot \operatorname{rad}(abc)^{\,1 + \frac{1}{n+1}} .
--   $$
--
--   The exponent is `1 + \varepsilon` with `\varepsilon = 1/(n+1)`, and the constant is the doubly exponential quantity `\exp(2^{2^{12n+89}})`. This is the release's own explicit form; the sharper explicit constants conjectured by Baker are deliberately not claimed. Choosing `n` with `1/(n+1) \le \varepsilon` and using `\operatorname{rad}(abc) \ge 1` recovers the qualitative `abc` conjecture with `K = \exp(2^{2^{12n+89}})`, so this is the strongest of the four forms published in this mission.
--
--   **Formalization Note** The statement is the release's own declaration `Statements.abc_explicit`, copied verbatim. The exponent is written in Lean as `1 + 1 / (n + 1) : ℝ`, so the division is real division and not natural-number division; the constant is `Real.exp (2 ^ 2 ^ (12 * n + 89))`, where `^` is right-associative, so the tower is `2^{(2^{12n+89})}`. The variables `a`, `b` and `c` are implicit in the Lean declaration and are introduced by the hypotheses `0 < a`, `0 < b`, `a.Coprime b` and `a + b = c`.
-- source:
--   https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/Statements.lean#L73-L79 - abc-lean (https://github.com/lsernau/abc-lean), commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Apache-2.0, (c) 2026 Anthropic, PBC; a rewriting of the public Lean release of Alpoge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/). The Lean text and its comments were written by Claude (AI); the simplification is by Luke Sernau, with Claude.

import Mathlib
open UniqueFactorizationMonoid

namespace AbcLean.Goal
theorem abc_explicit :
  ∀ (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c),
    c ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by sorry
end AbcLean.Goal
