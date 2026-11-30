-- Prove2me | Theorems.hex_19.hex_e1.Thm_IDPDilation_proposition_23_expensive_columns
-- name    : IDPDilation.proposition_23_expensive_columns
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:31.342041+00:00
-- url     : https://prove2.me/theorems/19e19fab-5599-4676-88d4-1d3d763faea0
-- title:
--   Proposition 23 of [Lig26]: cheap solutions avoid the columns $j<i$
-- statement:
--   Let $1\le L$, $i\le\Gamma$, and give the columns $j\in[\Gamma]$ the costs $c_j=L^{\Gamma-j}$ of Proposition 23 of [Lig26]. If a vector $x\in\mathbb Z^\Gamma_{\ge0}$ is cheaper than $L$ times the cost of column $i$,
--
--   $$\sum_{j\in[\Gamma]}c_j\,x_j<L\cdot c_i=L^{\Gamma-i+1},$$
--
--   then $x$ uses no column $j<i$:
--
--   $$x_j=0\qquad\text{for all }j<i .$$
--
--   In the proof of Proposition 23, convexity of the value function bounds the cost of an optimal solution of $Ax=M[1;i]$ by roughly $M c_i<Lc_i$ whenever $M<L$. This lemma then shows that such a solution avoids the columns $j<i$, so the support-forcing argument (moment identity) applies and gives $i\mid M$.
--
--   **Formalization Note** Columns are 0-indexed (`Fin Γ`), so column $k$ has cost $L^{\Gamma-(k+1)}$; $x$ is a vector of natural numbers.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, pp. 30-31, proof of Proposition 23: 'We construct the 2 × Γ matrix A with columns A_i = [i; i^2] and c_i = L^{Γ−i}' ... any solution of Ax = M[1; i] that uses a column j < i has cost at least c_j = L^{Γ−j} ≥ L·c_i, which exceeds the bound obtained from convexity.

import Mathlib

namespace IDPDilation

theorem proposition_23_expensive_columns (Γ i L : ℕ) (hL : 1 ≤ L) (hi : i ≤ Γ) (x : Fin Γ → ℕ)
    (hcost : ∑ k : Fin Γ, L ^ (Γ - ((k : ℕ) + 1)) * x k < L * L ^ (Γ - i)) :
    ∀ j : Fin Γ, (j : ℕ) + 1 < i → x j = 0 := by sorry

end IDPDilation
