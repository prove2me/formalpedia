-- Prove2me | Theorems.hex_1a.hex_42.Thm_AutobidInapprox_clause_welfare_sum
-- name    : AutobidInapprox.clause_welfare_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:14:42.391637+00:00
-- url     : https://prove2.me/theorems/1a42b2e2-3db6-5310-b891-8a357494ddfb
-- title:
--   Welfare of the clause gadgets in the proof of Theorem 4.9
-- statement:
--   This is the final welfare estimate in the proof of Theorem 4.9 (p. 36, last display). It turns the per-clause bound (19) into a bound on the total welfare of the clause gadgets.
--
--   Let $\mathcal C$ be a finite set of clauses, let $\varepsilon\ge -1$ and $M>0$, and let $\delta\in\mathbb R$. For each clause $C\in\mathcal C$, let $\bar x_C\le 1$ be the average fraction of the incumbent clause item won by the clause autobidder. Over the rounds, the clause gadget of $C$ then produces average welfare
--   $$(1+\varepsilon)+(1-\bar x_C)+\bar x_C\,\frac{1+\varepsilon}{M}:$$
--   the clause autobidder's value $1+\varepsilon$ for its clause item, the incumbent's value $1$ for the part of the incumbent item it keeps, and the clause autobidder's value $(1+\varepsilon)/M$ for the part it wins. Let $h_C\in\mathbb R$ be such that (19) holds in the form $\bar x_C\ge 1-h_C-\delta$; in the proof, $h_C$ is the fraction of sound rounds in which some label in $C$ has multiplier at least $2$. Then
--   $$\sum_{C\in\mathcal C}\Bigl[(1+\varepsilon)+(1-\bar x_C)+\bar x_C\,\frac{1+\varepsilon}{M}\Bigr]\ \le\ |\mathcal C|\Bigl(1+\varepsilon+\delta+\frac{1+\varepsilon}{M}\Bigr)+\sum_{C\in\mathcal C}h_C .$$
--
--   With $M=1/\varepsilon$ and $\delta=\Theta(\varepsilon)$, the right-hand side is $|\mathcal C|+\sum_C h_C+|\mathcal C|\,\Theta(\varepsilon)$. This is the bound the paper combines with Feige's MaxCover hardness (Theorem 4.2) to obtain the $2e/(2e-1)-\varepsilon$ welfare gap.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, p. 36, last display (bound on (1/T) sum_t LWel(x^(t)))

import Mathlib

namespace AutobidInapprox

/-- **Welfare of the clause gadgets** (arXiv:2602.09110v1, proof of Theorem 4.9, p. 36, last display).
For each clause `C`, the average welfare of its gadget is `(1+ε) + (1 − x̄_C) + x̄_C (1+ε)/M`, where
`x̄_C ≤ 1` is the average fraction of the incumbent clause item won by the clause autobidder. If (19)
gives `x̄_C ≥ 1 − h_C − δ`, the total is at most `|C| (1 + ε + δ + (1+ε)/M) + Σ_C h_C`. -/
theorem clause_welfare_sum {C : Type} [Fintype C] (ε δ M : ℝ) (xbar h : C → ℝ)
    (hε : -1 ≤ ε) (hM : 0 < M) (hx1 : ∀ c, xbar c ≤ 1)
    (h19 : ∀ c, 1 - h c - δ ≤ xbar c) :
    ∑ c, ((1 + ε) + (1 - xbar c) + xbar c * ((1 + ε) / M)) ≤
      Fintype.card C * (1 + ε + δ + (1 + ε) / M) + ∑ c, h c := by
  sorry

end AutobidInapprox
