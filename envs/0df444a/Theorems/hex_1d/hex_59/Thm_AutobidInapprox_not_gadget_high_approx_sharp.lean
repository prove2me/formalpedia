-- Prove2me | Theorems.hex_1d.hex_59.Thm_AutobidInapprox_not_gadget_high_approx_sharp
-- name    : AutobidInapprox.not_gadget_high_approx_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:28:59.202528+00:00
-- url     : https://prove2.me/theorems/1d59f538-f732-5e7d-bb5b-5570312a6557
-- title:
--   Sharpness: the approximate NOT gadget fails at $\beta=\epsilon/(2+2\epsilon)$
-- statement:
--   Remark 2.7 asserts that the reduction of Section 3 "readily carries over" to $\beta$-approximate equilibria (Definition 2.5). For the NOT gadget (Lemma 3.9, case $m=M$), the [approximate version](p2m:theorem/d8da342a-d874-5f65-ae9f-0d45ea9dcb18) needs the slack condition
--
--   $$
--   \beta(2+2\epsilon)<\epsilon .
--   $$
--
--   This theorem shows that the condition is **sharp**: at $\beta=\dfrac{\epsilon}{2+2\epsilon}$, i.e. $\beta(2+2\epsilon)=\epsilon$, the NOT gadget fails to negate.
--
--   Let $\epsilon>0$, put $\beta=\epsilon/(2+2\epsilon)$, and let $M$ satisfy $1+2\epsilon<(1-\beta)^4M$. There is an instance with four autobidders and three items, valuations
--
--   | | item 0 | item 1 | item 2 |
--   |---|---|---|---|
--   | output $o$ (autobidder 0) | $1+\epsilon$ | $1$ | $1/M$ |
--   | input (autobidder 1) | $1/M$ | $0$ | $0$ |
--   | reserve bidder (autobidder 2) | $0$ | $1+2\epsilon$ | $0$ |
--   | reserve bidder (autobidder 3) | $0$ | $0$ | $1$ |
--
--   and multiplier cap $M$, together with a $\beta$-approximate autobidding equilibrium $(m,x)$, such that:
--
--   1. the prices faced by $o$ satisfy every price hypothesis of the approximate NOT lemma: $p_0=1$ (the input bids $M\cdot\frac1M$), $1+2\epsilon\le p_1\le\frac{1+2\epsilon}{(1-\beta)^2}$, and $p_2\ge1$;
--   2. yet the output stays high: $(1-\beta)^3m_o>1+2\epsilon$. In fact $m_o=M$.
--
--   In the equilibrium, $o$ wins items 0 and 1. Its approximate RoS constraint is tight:
--
--   $$
--   (1-\beta)(1+(1+2\epsilon))=2+\epsilon=(1+\epsilon)+1 .
--   $$
--
--   So Remark 2.7 holds only when the approximation slack $\beta$ is small compared with the gadget parameter $\epsilon$, with threshold exactly $\beta=\epsilon/(2+2\epsilon)$ for the NOT gadget.
--
--   **Formalization Note** The reserve prices of Table 3 are supplied here by two fixed bidders. This suffices because the approximate NOT lemma is stated in terms of the prices faced by $o$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.9 (p. 14) and its proof (p. 28, case m = M), Table 3; Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Sharpness of the slack condition in the approximate NOT gadget** (arXiv:2602.09110v1,
Lemma 3.9 and its proof, p. 28, case `m = M`; Table 3; Definition 2.5 and Remark 2.7). The
hypothesis `β(2 + 2ε) < ε` of the approximate NOT lemma cannot be weakened to `≤`: for
`β = ε/(2 + 2ε)` and every `M` with `1 + 2ε < (1 − β)⁴ M`, there is an instance with a NOT gadget
(output `0` valuing items `0, 1, 2` at `1 + ε`, `1`, `1/M`) and a `β`-approximate autobidding
equilibrium in which the prices faced by the output are `p₀ = 1` (input at `M`),
`p₁ ∈ [1 + 2ε, (1 + 2ε)/(1 − β)²]` and `p₂ ≥ 1`, yet `(1 − β)³ m₀ > 1 + 2ε`: the output stays
high although the input is high. -/
theorem not_gadget_high_approx_sharp (ε M : ℝ) (hε : 0 < ε)
    (hM : 1 + 2 * ε < (1 - ε / (2 + 2 * ε)) ^ 4 * M) :
    ∃ (I : Instance (Fin 4) (Fin 3)) (m : Fin 4 → ℝ) (x : Fin 4 → Fin 3 → ℝ),
      I.M = M ∧ I.val 0 0 = 1 + ε ∧ I.val 0 1 = 1 ∧ I.val 0 2 = 1 / I.M ∧
      I.IsApproxEquilibrium (ε / (2 + 2 * ε)) m x ∧
      I.highestOther m 0 0 = 1 ∧ 1 + 2 * ε ≤ I.highestOther m 0 1 ∧
      (1 - ε / (2 + 2 * ε)) ^ 2 * I.highestOther m 0 1 ≤ 1 + 2 * ε ∧
      1 ≤ I.highestOther m 0 2 ∧ 1 + 2 * ε < (1 - ε / (2 + 2 * ε)) ^ 3 * m 0 := by
  sorry

end AutobidInapprox
