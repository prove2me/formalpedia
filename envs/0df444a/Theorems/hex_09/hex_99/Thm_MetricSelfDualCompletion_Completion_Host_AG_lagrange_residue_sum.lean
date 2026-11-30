-- Prove2me | Theorems.hex_09.hex_99.Thm_MetricSelfDualCompletion_Completion_Host_AG_lagrange_residue_sum
-- name    : MetricSelfDualCompletion.Completion.Host.AG.lagrange_residue_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:32:42.21532+00:00
-- url     : https://prove2.me/theorems/0999ebb5-c8d3-578a-afeb-5ad272f0ead2
-- title:
--   Lagrange residue identity $\sum_{\beta} p(\beta)/\pi'(\beta)=0$
-- statement:
--   Let $K$ be a field, $s\subseteq K$ a finite set of $N$ distinct elements, and $p\in K[X]$ a polynomial with $\deg p\le N-2$. Then
--   $$\sum_{\beta\in s}\ p(\beta)\prod_{\gamma\in s\setminus\{\beta\}}(\beta-\gamma)^{-1}=0 .$$
--   Equivalently, with $\pi(X)=\prod_{\gamma\in s}(X-\gamma)$, we have $\sum_{\beta\in s}p(\beta)/\pi'(\beta)=0$.
--
--   This is the residue theorem on $\mathbb P^1$ in Lagrange-interpolation form: the left-hand side is the coefficient of $X^{N-1}$ in the interpolation polynomial of $p$ on $s$, which equals $p$ itself because $\deg p<N$. In the AG-code construction it gives the orthogonality of the code to $v\cdot C_{\mathcal L}(G_3)$ with column multipliers $v_P=1/\pi'(P(x_0))$. There $s=\mathbb F_{256}\setminus\mathbb F_{16}$, so $N=240$, and the relevant traces are polynomials of degree at most $238$.
--
--   **Formalization Note.** A zero polynomial has `natDegree` $0$, so it is covered by the hypothesis `p.natDegree + 2 ≤ s.card`.
-- source:
--   Stichtenoth, Algebraic Function Fields and Codes (2nd ed.), residue theorem Cor. 4.3.3 applied to P^1; Lagrange interpolation leading coefficient

import Mathlib

namespace MetricSelfDualCompletion.Completion.Host.AG
theorem lagrange_residue_sum {K : Type} [Field K] [DecidableEq K] (s : Finset K) (p : Polynomial K)
    (hp : p.natDegree + 2 ≤ s.card) :
    ∑ β ∈ s, p.eval β * ∏ γ ∈ s.erase β, (β - γ)⁻¹ = 0 := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
