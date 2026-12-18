-- Prove2me | Theorems.hex_14.hex_75.Thm_AutobidInapprox_incumbent_tail_bound
-- name    : AutobidInapprox.incumbent_tail_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:29:40.181636+00:00
-- url     : https://prove2.me/theorems/1475b7f5-4b1a-573f-9824-b4a6f3a9c740
-- title:
--   Incumbent tail bound in the proof of Theorem 4.9
-- statement:
--   This is the incumbent tail bound from the proof of Theorem 4.9.
--
--   Let $\varepsilon>0$ and $M>0$. For rounds $\tau$, let $x_\tau\le1$ be the fraction of the incumbent clause item won by the clause autobidder, and let $m_\tau$ be the clause autobidder's multiplier. Suppose $m_\tau\ge M$ for every $\tau\in[t_1+1,T]$, and that the incumbent's $\beta$-approximate RoS constraint gives
--   $$\mu t_1+\sum_{\tau=t_1+1}^{T}(1-x_\tau)\;\ge\;\sum_{\tau=t_1+1}^{T}(1-x_\tau)\,\frac{1+\varepsilon}{M}\,m_\tau-\beta T.$$
--   Then
--   $$\sum_{\tau=t_1+1}^{T}(1-x_\tau)\le\frac{\mu t_1+\beta T}{\varepsilon}.$$
--   If moreover $\mu=\varepsilon^2$, $\beta\le\varepsilon^2$ and $t_1\le T$, then
--   $$\sum_{\tau=t_1+1}^{T}(1-x_\tau)\le 2\varepsilon T.$$
--
--   In the proof of Theorem 4.9 this shows that, once the clause autobidder's multiplier has risen to $M$, the incumbent keeps only an $O(\varepsilon)$ share of the clause item.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, p. 36 (RoS of the incumbent clause autobidder; parameters μ = ε², β = min{ε², ηM})

import Mathlib

namespace AutobidInapprox
/-- **Incumbent tail bound** (arXiv:2602.09110v1, proof of Theorem 4.9, p. 36). Let `x τ ≤ 1` be
the fraction of the incumbent clause item won by the clause autobidder in round `τ`, and suppose the
clause autobidder's multiplier is at least `M` in every round of `[t₁ + 1, T]`. If the incumbent's
`β`-approximate RoS constraint reads
`μ t₁ + Σ_{τ = t₁+1}^{T} (1 − x τ) ≥ Σ_{τ = t₁+1}^{T} (1 − x τ) · ((1+ε)/M) m τ − βT`, then
`Σ_{τ = t₁+1}^{T} (1 − x τ) ≤ (μ t₁ + βT)/ε`; with `μ = ε²`, `β ≤ ε²` and `t₁ ≤ T` this is at most
`2εT`. -/
theorem incumbent_tail_bound (ε μ β M : ℝ) (hε : 0 < ε) (hM : 0 < M) (T t₁ : ℕ)
    (x m : ℕ → ℝ) (hx : ∀ τ ∈ Finset.Icc (t₁ + 1) T, x τ ≤ 1)
    (hm : ∀ τ ∈ Finset.Icc (t₁ + 1) T, M ≤ m τ)
    (hros : μ * t₁ + ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ) ≥
      ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ) * ((1 + ε) / M * m τ) - β * T) :
    ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ) ≤ (μ * t₁ + β * T) / ε ∧
      (μ = ε ^ 2 → β ≤ ε ^ 2 → t₁ ≤ T → ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ) ≤ 2 * ε * T) := by
  sorry

end AutobidInapprox
