-- Prove2me | Theorems.hex_32.hex_3b.Thm_AutobidInapprox_label_gadget_K_choice
-- name    : AutobidInapprox.label_gadget_K_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:10:22.730865+00:00
-- url     : https://prove2.me/theorems/323b25f0-5a30-50a2-a94f-bfb65d60b7bf
-- title:
--   The choice $K\ge M|\Sigma|/\epsilon'$ keeps label-gadget multipliers in $[1,1+\epsilon']\cup\{M\}$
-- statement:
--   On p. 14 the paper states: "for any $K\ge M|\Sigma|/\epsilon'$, Lemma 3.6 implies that every multiplier in the label assignment satisfies $m_{u,\sigma}\in[1,1+\epsilon']\cup\{M\}$." [Lemma 3.6](p2m:theorem/1eebe145-d222-57bc-ba0a-20c6e7a814bd) gives two alternatives ([computations](p2m:theorem/04d86365-4c2f-56fa-a6e1-836a3ac8d694)):
--
--   1. all multipliers are at most $1+M|\Sigma|/K$; or
--   2. the top multiplier is $M$ and the second highest is at most $1+(M+|\Sigma|)/K$.
--
--   This lemma checks that the choice of $K$ puts both bounds within $\epsilon'$ of $1$.
--
--   Let $M\ge2$, $|\Sigma|\ge2$, $\epsilon'>0$ and $K\ge M|\Sigma|/\epsilon'$. Then
--
--   $$\frac{M|\Sigma|}{K}\ \le\ \epsilon'\qquad\text{and}\qquad\frac{M+|\Sigma|}{K}\ \le\ \epsilon'.$$
--
--   The second bound uses $M+|\Sigma|\le M|\Sigma|$, which holds once $M,|\Sigma|\ge2$. For $|\Sigma|=1$ it can fail: with $K=M/\epsilon'$, $(M+1)/K=\epsilon'(M+1)/M>\epsilon'$. Since the reduction takes $M$ large and $|\Sigma|=\Sigma(\delta)$ from Theorem 3.3, the condition holds in all uses.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.2, p. 14: 'for any K >= M|Sigma|/eps', Lemma 3.6 implies that every multiplier in the label assignment satisfies m_{u,sigma} in [1,1+eps'] U {M}'

import Mathlib
noncomputable section

namespace AutobidInapprox
/-- **The choice `K ≥ M|Σ|/ε'` in Section 3.2** (arXiv:2602.09110v1, p. 14: "for any `K ≥ M|Σ|/ε'`,
Lemma 3.6 implies that every multiplier in the label assignment satisfies
`m_{u,σ} ∈ [1, 1+ε'] ∪ {M}`"). With alphabet size `σ = |Σ| ≥ 2`, `M ≥ 2`, `ε' > 0` and
`K ≥ Mσ/ε'`, both alternatives of Lemma 3.6 are within `ε'` of `1`: `Mσ/K ≤ ε'` and
`(M + σ)/K ≤ ε'`. Without `M, σ ≥ 2` the second bound can fail (e.g. `σ = 1`). -/
theorem label_gadget_K_choice (M σ K ε' : ℝ) (hM : 2 ≤ M) (hσ : 2 ≤ σ) (hε : 0 < ε')
    (hK : M * σ / ε' ≤ K) :
    M * σ / K ≤ ε' ∧ (M + σ) / K ≤ ε' := by
  sorry
end AutobidInapprox
