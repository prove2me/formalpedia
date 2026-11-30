-- Prove2me | Theorems.hex_37.hex_45.Thm_FoundationsML_MultiClass_binomial_lower_deviation_probability_bound
-- name    : FoundationsML.MultiClass.binomial_lower_deviation_probability_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:47:11.599964+00:00
-- url     : https://prove2.me/theorems/3745173c-06b4-4c46-adb6-a65e14dcb163
-- title:
--   $P\{\frac12<\frac1nS_n+\gamma\}\le1-\frac c{\sqrt n}e^{-4n\gamma^2}$ for $S_n\sim\mathrm{Bin}(n,\frac12)$, $0\le\gamma\le\frac12$ (Koltchinskii–Panchenko, proof of Prop. 1)
-- statement:
--   In the proof of their Proposition 1, Koltchinskii and Panchenko need the following lower-tail estimate for a symmetric binomial variable. It is used for every margin level $\gamma_k\le1/2$.
--
--   Let $S_n=\sum_{i=1}^nI(\varepsilon_i=-1)$ for i.i.d. Rademacher signs $\varepsilon_i$, so that $S_n\sim\mathrm{Bin}(n,1/2)$. There is an absolute constant $c>0$ such that for all $n\ge1$ and all $\gamma\in[0,1/2]$,
--   $$
--   P\Big\{\tfrac12<\tfrac1nS_n+\gamma\Big\}\ \le\ 1-\frac{c}{\sqrt n}\,e^{-4n\gamma^2}.
--   $$
--
--   In other words, $S_n/n$ falls at least $\gamma$ below its mean with probability at least $cn^{-1/2}e^{-4n\gamma^2}$. The paper writes this as $P\{\frac12<\frac1n\sum_{i\le n}I(\varepsilon_i^k=-1)+\gamma_k\}\le1-cn^{-1/2}\exp(-4n\gamma_k^2)$. It derives it from $\binom n{k_0}2^{-n}\ge cn^{-1/2}\exp(-4n\delta^2)$ with $k_0\approx n/2-\delta n$, i.e. (2.11). This estimate makes the product $\prod_{k\in K}(1-cn^{-1/2}e^{-4n\gamma_k^2})$ tend to $0$, which proves the proposition.
--
--   **Formalization Note** The probability is written as $2^{-n}\sum\binom nj$ over the integers $0\le j\le n$ with $\frac12<\frac jn+\gamma$, the exact law of $S_n$. The constant is existential and the bound holds for every $n\ge1$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, proof of Proposition 1, p. 10: 'It follows from (2.11) that P(1/2 < n^{-1} sum_{i<=n} I(eps_i^k = -1) + gamma_k) <= 1 - c n^{-1/2} exp(-4 n gamma_k^2)', used for gamma_k <= 1/2

import Mathlib

namespace FoundationsML.MultiClass

open Real Nat
theorem binomial_lower_deviation_probability_bound : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / 2 →
    (∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => (1 : ℝ) / 2 < (j : ℝ) / n + γ),
        (n.choose j : ℝ)) / 2 ^ n ≤
      1 - c / Real.sqrt n * Real.exp (-4 * n * γ ^ 2) := by sorry

end FoundationsML.MultiClass
