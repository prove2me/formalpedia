-- Prove2me | Theorems.hex_16.hex_34.Thm_AutobidInapprox_label_gadget_K_choice_approx
-- name    : AutobidInapprox.label_gadget_K_choice_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:22:26.038486+00:00
-- url     : https://prove2.me/theorems/1634757c-b546-554b-84c9-8a7d83124b19
-- title:
--   Choice of $K\ge 2M|\Sigma|/\epsilon'$ for the label gadget under $\beta$-approximate equilibria
-- statement:
--   This is the parameter choice of Section 3.2 (p. 14: "for any $K\ge M|\Sigma|/\epsilon'$, Lemma 3.6 implies that every multiplier in the label assignment satisfies $m_{u,\sigma}\in[1,1+\epsilon']\cup\{M\}$") adapted to **approximate** autobidding equilibria (Definition 2.5, Remark 2.7).
--
--   Let $n\ge0$ (the number of labels $|\Sigma|$), $M\in\mathbb R$ and $\epsilon'>0$, and let the approximation parameter satisfy
--
--   $$
--   0\le\beta\le\frac{\epsilon'}{4(1+\epsilon')}.
--   $$
--
--   If $K>0$ and $K\ge\dfrac{2Mn}{\epsilon'}$, then
--
--   $$
--   Mn+K\le(1-\beta)^2(n+K)(1+\epsilon')\qquad\text{and}\qquad Mn+K\le(1-\beta)K(1+\epsilon').
--   $$
--
--   These are exactly the two hypotheses on $K$ of the [approximate label-assignment dichotomy](p2m:theorem/4e5f8737-9bc5-5f35-9150-526d48d24185). Hence, with $\beta=O(\epsilon')$ and $K=\Theta(M|\Sigma|/\epsilon')$ as in the paper, every approximate equilibrium encodes a partial labeling with "False" $\le1+\epsilon'$ and "True" $\ge(1-\beta)M$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.2, p. 14 ('for any K >= M|Sigma|/eps', Lemma 3.6 implies ...'); Definition 2.5 and Remark 2.7

import Mathlib

namespace AutobidInapprox

/-- **Choice of `K` for the label gadget under approximate equilibria** (arXiv:2602.09110v1,
Section 3.2, p. 14: "for any `K ≥ M|Σ|/ε′`, Lemma 3.6 implies ..."; Definition 2.5 and
Remark 2.7). Let `n ≥ 0` (the number of labels), `M ∈ ℝ`, `ε′ > 0`, and
`0 ≤ β ≤ ε′/(4(1 + ε′))`. If `K > 0` and `K ≥ 2 M n / ε′`, then
`M n + K ≤ (1 − β)²(n + K)(1 + ε′)` and `M n + K ≤ (1 − β) K (1 + ε′)`; these are the hypotheses on `K`
of the approximate label-assignment dichotomy. -/
theorem label_gadget_K_choice_approx (n M K β ε' : ℝ) (hn : 0 ≤ n) (hε : 0 < ε')
    (hβ0 : 0 ≤ β) (hβ : β ≤ ε' / (4 * (1 + ε'))) (hK : 0 < K) (hKM : 2 * M * n / ε' ≤ K) :
    M * n + K ≤ (1 - β) ^ 2 * (n + K) * (1 + ε') ∧ M * n + K ≤ (1 - β) * K * (1 + ε') := by
  sorry

end AutobidInapprox
