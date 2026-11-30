-- Prove2me | Theorems.hex_47.hex_8f.Thm_FoundationsML_MultiClass_levy_rate_example_random_entropy_bound
-- name    : FoundationsML.MultiClass.levy_rate_example_random_entropy_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:19:16.536693+00:00
-- url     : https://prove2.me/theorems/478fd2b1-53a2-58bb-ada7-d5ab863d882d
-- title:
--   Proposition 2 example: $a_k=(2\log(k+1))^{-1/\alpha}\le u/2$ for $k\ge N$, so $H_{d_{P_n,2}}(\mathcal F;u)\le\log N$ when $2\log N\ge(u/2)^{-\alpha}$
-- statement:
--   This is the entropy estimate in the proof of Proposition 2 of Koltchinskii and Panchenko. Proposition 2 shows that the rate $n^{-1/(2+\alpha)}$ of Theorem 9 for uniform convergence of empirical margin distributions in Lévy distance cannot be improved. Its example satisfies the random entropy condition (4.2) because of the following deterministic estimate.
--
--   Let $\alpha\in(0,2]$ and $\beta=\frac1\alpha-\frac12$. The observations are sequences $X=(X_k)_{k\ge1}$ with coordinates $X_k=\varepsilon_k a_k$, where $\varepsilon_k\in\{-1,1\}$ and
--   $$
--   a_k=\big(2\log(k+1)\big)^{-1/2-\beta}=\big(2\log(k+1)\big)^{-1/\alpha}.
--   $$
--   The class $\mathcal F=\{f_k:k\ge1\}$ consists of the coordinate functions $f_k(X)=X_k$. For observations $X^1,\dots,X^n$ with signs $\varepsilon^i_k$, write
--   $$
--   d_{P_n,2}(f_k,f_m)=\Big(\frac1n\sum_{i=1}^n\big(\varepsilon^i_ka_k-\varepsilon^i_ma_m\big)^2\Big)^{1/2}.
--   $$
--   Let $u>0$ and let $N$ satisfy $2\log N\ge(u/2)^{-\alpha}$. Then:
--
--   1. $|f_k|\le a_k\le u/2$ for all $k\ge N$;
--   2. for every choice of signs, $d_{P_n,2}(f_k,f_N)\le u$ for all $k\ge N$;
--   3. consequently $\{f_1,\dots,f_N\}$ is a $u$-net of $\mathcal F$ for $d_{P_n,2}$: every $f_k$, $k\ge1$, is within distance $u$ of some $f_m$ with $1\le m\le N$.
--
--   Taking the smallest such $N$ gives $H_{d_{P_n,2}}(\mathcal F;u)\le\log N\le Du^{-\alpha}$, which is condition (4.2) of Theorem 9.
--
--   **Formalization Note** The signs are an arbitrary array $\varepsilon:\{1..n\}\times\mathbb N\to\{-1,1\}$; the estimate is deterministic. The condition $2\log N\ge(u/2)^{-\alpha}$ forces $N\ge2$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, Section 4, proof of Proposition 2, verification of condition (4.2), p. 22 (arXiv version)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem levy_rate_example_random_entropy_bound (α : ℝ) (hα0 : 0 < α) (hα2 : α ≤ 2) (u : ℝ) (hu : 0 < u) (N : ℕ)
    (hN : (u / 2) ^ (-α) ≤ 2 * Real.log N) :
    let β : ℝ := 1 / α - 1 / 2
    let a : ℕ → ℝ := fun k => (2 * Real.log (k + 1)) ^ (-(1 / 2 + β))
    let d : (n : ℕ) → (Fin n → ℕ → ℝ) → ℕ → ℕ → ℝ := fun n ε k m =>
      Real.sqrt ((1 / (n : ℝ)) * ∑ i, (ε i k * a k - ε i m * a m) ^ 2)
    (∀ k : ℕ, N ≤ k → a k ≤ u / 2) ∧
    ∀ (n : ℕ) (ε : Fin n → ℕ → ℝ), (∀ i k, ε i k = 1 ∨ ε i k = -1) →
      (∀ k : ℕ, N ≤ k → d n ε k N ≤ u) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ d n ε k m ≤ u) := by sorry

end FoundationsML.MultiClass
