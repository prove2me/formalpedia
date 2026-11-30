-- Prove2me | Theorems.hex_0a.hex_b0.Thm_MetricSelfDualCompletion_Completion_Host_AG_poly_qpow_split
-- name    : MetricSelfDualCompletion.Completion.Host.AG.poly_qpow_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:21.303911+00:00
-- url     : https://prove2.me/theorems/0ab0244a-4266-4446-b476-e0a73607c7e6
-- title:
--   $p=\sum_{j<Q}X^j\delta_j^Q$ over $\mathbb F_{256}$
-- statement:
--   Splitting a polynomial over $\mathbb F_{256}$ into $Q$-th powers along residues of exponents.
--
--   Let $\kappa,N\ge0$, $Q=16^{\kappa}$, and let $p\in\mathbb F_{256}[X]$ with $\deg p<NQ$. Then there are polynomials $\delta_j\in\mathbb F_{256}[X]$ ($j\ge0$) with $\deg\delta_j<N$ for every $j$ and
--   $$p=\sum_{j=0}^{Q-1}X^{j}\,\delta_j^{\,Q}.$$
--
--   This holds because $\mathbb F_{256}$ is perfect of characteristic $2$ and $Q$ is a power of $2$: the coefficient of $X^{mQ+j}$ in $p$ is the $Q$-th power of a unique element, which becomes the $m$-th coefficient of $\delta_j$. In other words, $\mathbb F_{256}[X]$ is free over $\mathbb F_{256}[X^Q]=\mathbb F_{256}[X]^Q$ with basis $1,X,\dots,X^{Q-1}$, with explicit degree control.
--
--   In the explicit AG construction this is the $x_0$-adic Cartier decomposition used in two places. In the generation argument, a trace polynomial $\gamma_a$ of degree $<120Q^*$ is written as $\sum_jx_0^j\delta_{a,j}^{Q^*}$ with $\deg\delta_{a,j}\le119$. In the orthogonality argument, $\Lambda_\beta$ extracts $\delta_0(\beta)^{Q^*}$.
-- source:
--   Stichtenoth, Algebraic Function Fields and Codes, §4.2 (Cartier operator, x-adic decomposition f = Σ x^j u_j^p); Chao–Liu–Li–Ma–Wang, Quasilinear Encoding via Short Cartier Bases, §3

import Mathlib
import Definitions.hex_80.hex_10.Def_QEC_Coding_FiniteFieldMultiplication_Field

namespace MetricSelfDualCompletion.Completion.Host.AG
open QEC.Coding Polynomial
theorem poly_qpow_split (κ N : ℕ) (p : Polynomial F256) (hp : p.natDegree < N * 16 ^ κ) :
    ∃ δ : ℕ → Polynomial F256, (∀ j, (δ j).natDegree < N) ∧
      p = ∑ j ∈ Finset.range (16 ^ κ), X ^ j * δ j ^ (16 ^ κ) := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
