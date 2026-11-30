-- Prove2me | Theorems.hex_2c.hex_42.Thm_TestingEstimation_Dense_Main_budget
-- name    : TestingEstimation.Dense.Main.budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:52:29.976424+00:00
-- url     : https://prove2.me/theorems/2c42291e-4baf-4eb3-86af-b8bfd04cfa46
-- title:
--   Polynomial query budget of the estimator
-- statement:
--   Fix positive constants $C_1$ (from Proposition 1) and $c_*,C_*$ (from Theorem 3). There are $C>0$ and $d\in\mathbb N$ such that the following holds. Let $0<\varepsilon<1$, $q\in\mathbb R$, $X=\max\{1,q\}+1/\varepsilon$, and let $s\ge2$ be an integer with $s\le C_1\max\{1,q\}\log_2(100/\varepsilon)$. Let $K=\binom s2$, $\gamma=\varepsilon/(100(1+4K))$, and let $Q\ge1$ satisfy $\log_2Q\le(\gamma^{-2}+1)\cdot3s^2$. Put $\theta=\varepsilon/(24\max\{C_*,1\})$, $L=\log_2(Qs^2/\theta)$,
--
--   $$m=\lceil c_*s^{12}\theta^{-6}L^2\rceil,\qquad N_0=\max\{\lceil c_*^2s^{24}\theta^{-13}L^4\rceil,\,m,\,2s^2\},\qquad T=\lceil432/\varepsilon^2\rceil.$$
--
--   Then
--
--   $$\binom{N_0}{2}\le C X^d\qquad\text{and}\qquad T\binom m2\le C X^d.$$
--
--   These are the two query counts of the algorithm in the proof of Theorem 2 (reading a small graph in full, and reading $T$ sampled $m$-sets); the lemma says they are polynomial in $\max\{1,q(\varepsilon/100)\}$ and $1/\varepsilon$ with absolute constants.
-- source:
--   Paper: Carenini, Kushnir, Seth, Shapira, Testing Implies Distance Estimation with Polynomial Loss (STOC 2027 submission #583), proof of Theorem 2, pp. 16-17 (The algorithm; Correctness for n > N_0; Query complexity).

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

noncomputable section
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

namespace TestingEstimation.Dense.Main

theorem budget (C1 c C2 : ℝ) (h1 : 0 < C1) (hc : 0 < c) (h2 : 0 < C2) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (ε qv : ℝ) (s : ℕ) (Q : ℝ), 0 < ε → ε < 1 → 2 ≤ s →
      (s:ℝ) ≤ C1 * max 1 qv * logTwo (1/(ε/100)) → 1 ≤ Q →
      logTwo Q ≤ (((ε / (100 * (1 + 4 * (s.choose 2 : ℝ))))^2)⁻¹ + 1) * (3 * (s:ℝ)^2) →
      let θ : ℝ := ε / (24 * max C2 1)
      let L : ℝ := logTwo (Q * (s:ℝ)^2 / θ)
      let m : ℕ := ⌈c * (s:ℝ)^12 * (θ^6)⁻¹ * L^2⌉₊
      let N0 : ℕ := max (max ⌈c^2 * (s:ℝ)^24 * (θ^13)⁻¹ * L^4⌉₊ m) (2 * s^2)
      let T : ℕ := ⌈432 / ε^2⌉₊
      ((N0.choose 2 : ℕ) : ℝ) ≤ C * (max 1 qv + 1/ε)^d ∧
        (T : ℝ) * (m.choose 2 : ℝ) ≤ C * (max 1 qv + 1/ε)^d := by sorry

end TestingEstimation.Dense.Main
