-- Prove2me | Theorems.hex_2b.hex_24.Thm_FoundationsML_MultiClass_neural_network_gaussian_complexity_recursion_odd_bounded_sup
-- name    : FoundationsML.MultiClass.neural_network_gaussian_complexity_recursion_odd_bounded_sup
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:38:24.121793+00:00
-- url     : https://prove2.me/theorems/2b244a67-a5ad-5228-a3e8-3085c29ac2ad
-- title:
--   Theorem 13 Remark, odd sigmoids: $\mathbb E\sup_{\mathcal H_l}|n^{-1}\sum g_if(X_i)|\le\prod_j(L_jA_j+1)\,\mathbb E\sup_{\mathcal H}|\cdot|$ (bounded classes)
-- statement:
--   This is the odd-sigmoid case of the Gaussian-complexity recursion for feedforward neural networks, stated in the Remark after Theorem 13 of Koltchinskii and Panchenko: for odd sigmoids the factor $\prod_j(2L_jA_j+1)$ improves to $\prod_j(L_jA_j+1)$. Here the Gaussian complexity is the expectation of the genuine supremum over a bounded class, as in the paper.
--
--   Fix $n\ge1$ sample points and represent every function by its vector of values $v=(f(X_1),\dots,f(X_n))\in\mathbb R^n$. For a bounded set $V\subseteq\mathbb R^n$ let
--   $$
--   G(V)=\mathbb E_g\sup_{v\in V}\Big|\frac1n\sum_{i=1}^ng_iv_i\Big| ,
--   $$
--   where $g_1,\dots,g_n$ are i.i.d. standard Gaussian variables; this is $G_n$ of the corresponding function class, conditionally on the sample.
--
--   For $j\ge1$ let $\sigma_j:\mathbb R\to\mathbb R$ be $L_j$-Lipschitz and odd,
--   $$
--   \sigma_j(-u)=-\sigma_j(u)\qquad(u\in\mathbb R),
--   $$
--   and let $L_j,A_j\ge0$. Let $\mathcal H_0\subseteq\mathbb R^n$ be bounded (the base class on the sample), and define recursively
--   $$
--   \mathcal H_{j}=\Big\{\sigma_j\circ u:\ u\in A_j\,\mathrm{conv}\big(\mathcal H_{j-1}\cup(-\mathcal H_{j-1})\cup\{0\}\big)\Big\}\cup\mathcal H_{j-1},
--   $$
--   where $\sigma_j\circ u=(\sigma_j(u_1),\dots,\sigma_j(u_n))$. The set $A_j\,\mathrm{conv}(\mathcal H_{j-1}\cup-\mathcal H_{j-1}\cup\{0\})$ is the set of combinations $\sum_kw_kh_k$ with $h_k\in\mathcal H_{j-1}$ and $\sum_k|w_k|\le A_j$, so $\mathcal H_j$ is the paper's class $\mathcal H_j(A_1,\dots,A_j)$ of networks with $j$ layers of neurons. Then every $\mathcal H_l$ is bounded and
--   $$
--   G(\mathcal H_l)\le\prod_{j=1}^l\big(L_jA_j+1\big)\,G(\mathcal H_0).
--   $$
--
--   Combined with Theorem 2 it gives Theorem 13 with the improved factor, for example for $\sigma_j=\tanh$. A variant using the supremum over finite subfamilies is [neural_network_gaussian_complexity_recursion_odd_sigmoid](p2m:theorem/5615ef2e-1d9c-58c2-97d2-c0391ab66973). The present statement bounds the expectation of the supremum itself, which is well defined because, for a bounded class, $g\mapsto\sup_{v\in V}|n^{-1}\sum_ig_iv_i|$ is Lipschitz.
--
--   **Formalization Note** The supremum is `⨆ v : V`. The class $\mathcal H_j$ is given by the recursion hypothesis `hrec`, using `convexHull` and pointwise scalar multiplication of sets.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, Remark after Theorem 13, p. 30 ('If the sigmoids are odd functions, the same factor in the case of general feedforward architecture of the network becomes prod (L_j A_j + 1)'), via the proof of Theorem 13, eqs. (6.1)-(6.3), pp. 29-30

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
open scoped Pointwise
theorem neural_network_gaussian_complexity_recursion_odd_bounded_sup (n : ℕ) (hn : 0 < n) (σ : ℕ → ℝ → ℝ) (Lc A : ℕ → ℝ)
    (hL : ∀ j, 0 ≤ Lc j) (hA : ∀ j, 0 ≤ A j) (hodd : ∀ j u, σ j (-u) = -σ j u)
    (hσL : ∀ j u v, |σ j u - σ j v| ≤ Lc j * |u - v|)
    (H : ℕ → Set (Fin n → ℝ)) (hH0 : Bornology.IsBounded (H 0))
    (hrec : ∀ j, H (j + 1) =
      (fun v : Fin n → ℝ => fun i => σ (j + 1) (v i)) '' (A (j + 1) • convexHull ℝ (H j ∪ -H j ∪ {0}))
        ∪ H j)
    (l : ℕ) :
    ∫ g, (⨆ v : H l, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      (∏ j ∈ range l, (Lc (j + 1) * A (j + 1) + 1)) *
        ∫ g, (⨆ v : H 0, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by sorry

end FoundationsML.MultiClass
