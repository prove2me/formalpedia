-- Prove2me | Theorems.hex_00.hex_92.Thm_AutobidInapprox_clause_win_average_shorttail
-- name    : AutobidInapprox.clause_win_average_shorttail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:27:37.599153+00:00
-- url     : https://prove2.me/theorems/00927861-193b-57cf-917c-6c0ca214ff49
-- title:
--   Average win bound (19) for a clause autobidder: short-tail case
-- statement:
--   This is the short-tail case of inequality (19) in the proof of Theorem 4.9 (p. 35): "If $T-t_1\le\alpha T$, then again (19) follows since the interval $[t_1,T]$ has negligible impact on the average."
--
--   Let $\varepsilon\ge 0$, $s\ge 0$, $\alpha, M\in\mathbb R$ with
--   $$c=(1+s)(1+\varepsilon)-\frac{1+\varepsilon}{M}\ge 1 .$$
--   For rounds $\tau=1,\dots,T$, let $x^{(\tau)}\in[0,1]$ be the fraction of the incumbent clause item won by the clause autobidder, and $p^{(\tau)}\ge 0$ the price it pays for its clause item. Let $t_0\le T$ and $t_1=t_0+1$. Suppose inequality (20) holds on the first $t_0$ rounds,
--   $$(1+\varepsilon)t_0+\frac{1+\varepsilon}{M}\sum_{\tau=1}^{t_0}x^{(\tau)}<(1+s)\Bigl(\sum_{\tau=1}^{t_0}p^{(\tau)}+(1+\varepsilon)\sum_{\tau=1}^{t_0}x^{(\tau)}\Bigr),$$
--   and the remaining interval is short, $T-t_1\le\alpha T$. Then
--   $$\sum_{\tau=1}^{T}x^{(\tau)}\ \ge\ T-(1+s)\sum_{\tau=1}^{T}p^{(\tau)}-(c-1)T-\alpha T-1 .$$
--
--   Dividing by $T$ gives (19) with error $(c-1)+\alpha+1/T=\Theta(\varepsilon)$ for $\alpha=\varepsilon$. This complements the [main case](p2m:theorem/8db7c3b8-e093-5202-93a0-c79f46f2e7d8) and the [contrary case](p2m:theorem/ab8e7269-8d54-5fe4-a9f1-9845314baeb5) of (19).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, p. 35 ('If T - t1 <= alpha T, then again (19) follows since the interval [t1, T] has negligible impact on the average')

import Mathlib

namespace AutobidInapprox

/-- **Average win bound (19), short-tail case** (arXiv:2602.09110v1, proof of Theorem 4.9, p. 35:
"If `T − t₁ ≤ αT`, then again (19) follows since the interval `[t₁, T]` has negligible impact on the
average"). Rounds `1, …, t₀` precede `t₁ = t₀ + 1`. If (20) holds on the first `t₀` rounds and the
tail is short, `T − t₀ − 1 ≤ αT`, then
`Σ_τ x^{(τ)} ≥ T − (1+s) Σ_τ p^{(τ)} − (c − 1) T − αT − 1` with `c = (1+s)(1+ε) − (1+ε)/M ≥ 1`. -/
theorem clause_win_average_shorttail (ε s M α : ℝ) (t₀ T : ℕ) (x p : ℕ → ℝ) (hT : t₀ ≤ T)
    (hx0 : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ x τ) (hx1 : ∀ τ ∈ Finset.Icc 1 T, x τ ≤ 1)
    (hp : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ p τ) (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hc : 1 ≤ (1 + s) * (1 + ε) - (1 + ε) / M)
    (h20 : (1 + ε) * t₀ + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t₀, x τ <
      (1 + s) * (∑ τ ∈ Finset.Icc 1 t₀, p τ + (1 + ε) * ∑ τ ∈ Finset.Icc 1 t₀, x τ))
    (hshort : (T : ℝ) - t₀ - 1 ≤ α * T) :
    (T : ℝ) - (1 + s) * ∑ τ ∈ Finset.Icc 1 T, p τ
        - ((1 + s) * (1 + ε) - (1 + ε) / M - 1) * T - α * T - 1 ≤ ∑ τ ∈ Finset.Icc 1 T, x τ := by
  sorry

end AutobidInapprox
