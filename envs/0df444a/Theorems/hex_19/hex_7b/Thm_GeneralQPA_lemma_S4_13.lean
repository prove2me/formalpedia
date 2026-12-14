-- Prove2me | Theorems.hex_19.hex_7b.Thm_GeneralQPA_lemma_S4_13
-- name    : GeneralQPA.lemma_S4_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:08.935613+00:00
-- url     : https://prove2.me/theorems/197bd96e-532c-51cb-bfba-2b85970a882a
-- title:
--   Lemma S4.13 — extensive products are geometric up to $O(n^{-1}s^t)$
-- statement:
--   Fix $s>1$, $\epsilon>0$ and an integer $c>0$. Let $\delta\ge\epsilon$ and $R\ge0$ with $n\delta\in\mathbb Z$ and $m=nR\in\mathbb Z_{>0}$, and $t\in\mathbb Z_{\ge0}$. Define $P^+_n(t)=\prod_{r=1}^m\big(1-\frac{t}{n\delta+r+c}\big)$ for $t<A^+_n=n\delta+c+1$ and $0$ otherwise, and (for $R\le\delta$) $P^-_n(t)=\prod_{r=1}^m\big(1-\frac{t}{n\delta-r+c}\big)$ for $t<A^-_n=n(\delta-R)+c$ and $0$ otherwise. Then, uniformly in $R$, $\delta$ and $t$,
--
--   $$P^+_n(t)=\Big(\frac{n\delta+c+1}{n(\delta+R)+c+1}\Big)^t+O^{(n)}_{c,\epsilon}(n^{-1}s^t),\qquad P^-_n(t)=\Big(\frac{n(\delta-R)+c}{n\delta+c}\Big)^t+O^{(n)}_{c,\epsilon}(n^{-1}s^t).$$
--
--   Differences from the source:
--   - encoding: δ ≥ ϵ with nδ ∈ ℤ and m = nR ∈ ℤ_{>0} → a = nδ ∈ ℤ with a ≥ nϵ and m ∈ ℕ, m > 0 (δ = a/n, R = m/n); reason: a reparametrization of the same data
--   - encoding: O^{(n)} / o-terms with subscripts → explicit ∃ K, N (resp. ∀ η ∃ N) quantifiers placed before the uniformly quantified variables; reason: Section S1 A
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.13, p. 26 (PDF 42)

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.13 (Geometric-type approximation for extensive products), PDF 42. Fix `s > 1`,
`ϵ > 0` and an integer `c > 0`. Write `a = nδ ∈ ℤ` (`δ = a/n ≥ ϵ`) and `m = nR ∈ ℤ_{>0}`. Then,
uniformly in `R`, `δ` and `t ∈ ℤ_{≥0}`,
`P^+_n(t) = ((nδ + c + 1)/(n(δ + R) + c + 1))^t + O^{(n)}_{c,ϵ}(n^{−1} s^t)` and, for `R ≤ δ`,
`P^-_n(t) = ((n(δ − R) + c)/(nδ + c))^t + O^{(n)}_{c,ϵ}(n^{−1} s^t)` (Eqs. (S147)–(S148)). -/
theorem lemma_S4_13 (s : ℝ) (hs : 1 < s) (ϵ : ℝ) (hϵ : 0 < ϵ) (c : ℤ) (hc : 0 < c) :
    ∃ K : ℝ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (a : ℤ) (m t : ℕ), 0 < m → (n : ℝ) * ϵ ≤ a →
      |extProdPlus a c m t - (((a : ℝ) + c + 1) / ((a : ℝ) + m + c + 1)) ^ t| ≤
          K * s ^ t / n ∧
        ((m : ℤ) ≤ a →
          |extProdMinus a c m t - (((a : ℝ) - m + c) / ((a : ℝ) + c)) ^ t| ≤ K * s ^ t / n) := by sorry

end GeneralQPA
