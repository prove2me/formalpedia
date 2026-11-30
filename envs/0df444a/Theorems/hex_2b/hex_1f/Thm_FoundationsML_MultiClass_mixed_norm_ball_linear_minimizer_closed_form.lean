-- Prove2me | Theorems.hex_2b.hex_1f.Thm_FoundationsML_MultiClass_mixed_norm_ball_linear_minimizer_closed_form
-- name    : FoundationsML.MultiClass.mixed_norm_ball_linear_minimizer_closed_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:11.184457+00:00
-- url     : https://prove2.me/theorems/2b1f9644-c506-58b9-8534-9d9f655bc91c
-- title:
--   Closed-form minimizer of $\langle w,v\rangle$ over the $\ell_{2,p}$ unit ball ($p=1$, $1<p<\infty$, $p=\infty$)
-- statement:
--   This is Proposition 19 of Lei, Dogan, Zhou and Kloft: the closed-form solution of the linear subproblem in their Frank–Wolfe algorithm for $\ell_p$-norm multi-class SVMs.
--
--   Let $v=(v_1,\dots,v_c)\in\mathbb R^{d\times c}$ have nonzero columns $v_j\in\mathbb R^d$ ($c\ge1$). For $w=(w_1,\dots,w_c)$ write $\langle w,v\rangle=\sum_{j=1}^c\langle w_j,v_j\rangle$ and $\|w\|_{2,p}=\big(\sum_j\|w_j\|_2^p\big)^{1/p}$, with $\|w\|_{2,\infty}=\max_j\|w_j\|_2$. Let $p^*$ be the conjugate exponent of $p$. Consider
--   $$
--   \min_{w\in\mathbb R^{d\times c}}\ \langle w,v\rangle\quad\text{subject to}\quad\|w\|_{2,p}\le1 .
--   $$
--   The minimum is $-\|v\|_{2,p^*}$, and it is attained at the following $w^*$.
--
--   1. **$1<p<\infty$**, $p^*=p/(p-1)$:
--   $$
--   w^*_j=-\Big(\sum_{k=1}^c\|v_k\|_2^{p^*}\Big)^{-1/p}\|v_j\|_2^{p^*-2}\,v_j .
--   $$
--   Then $\|w^*\|_{2,p}\le1$, $\langle w^*,v\rangle=-\big(\sum_j\|v_j\|_2^{p^*}\big)^{1/p^*}$, and $\langle w^*,v\rangle\le\langle w,v\rangle$ for every $w$ with $\|w\|_{2,p}\le1$.
--   2. **$p=\infty$**: $w^*_j=-\|v_j\|_2^{-1}v_j$. Then $\|w^*_j\|_2\le1$ for all $j$, $\langle w^*,v\rangle=-\sum_j\|v_j\|_2$, and $w^*$ minimizes over $\{w:\max_j\|w_j\|_2\le1\}$.
--   3. **$p=1$**: let $\bar j$ be the smallest index with $\|v_{\bar j}\|_2=\max_k\|v_k\|_2$, and put $w^*_{\bar j}=-\|v_{\bar j}\|_2^{-1}v_{\bar j}$ and $w^*_j=0$ for $j\ne\bar j$. Then $\sum_j\|w^*_j\|_2\le1$, $\langle w^*,v\rangle=-\|v_{\bar j}\|_2$, and $w^*$ minimizes over $\{w:\sum_j\|w_j\|_2\le1\}$.
--
--   Each Frank–Wolfe step therefore costs one pass over the gradient, which makes the algorithm practical for large numbers of classes.
--
--   **Formalization Note** Columns are vectors in `EuclideanSpace ℝ (Fin d)`, and real powers are `Real.rpow`. In case 3, $\bar j$ is given as a hypothesis: any index of maximal norm that precedes all other such indices.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 5, Proposition 19 (eqs. (31)-(32)), pp. 20-21; proof in Appendix C, p. 38

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem mixed_norm_ball_linear_minimizer_closed_form {d c : ℕ} (hc : 1 ≤ c) (v : Fin c → EuclideanSpace ℝ (Fin d)) (hv : ∀ j, v j ≠ 0) :
    (∀ p : ℝ, 1 < p →
      let q : ℝ := p / (p - 1)
      let w : Fin c → EuclideanSpace ℝ (Fin d) := fun j =>
        (-((∑ k, ‖v k‖ ^ q) ^ (-1 / p) * ‖v j‖ ^ (q - 2))) • v j
      (∑ j, ‖w j‖ ^ p) ^ (1 / p) ≤ 1 ∧
      ∑ j, inner ℝ (w j) (v j) = -(∑ j, ‖v j‖ ^ q) ^ (1 / q) ∧
      ∀ u : Fin c → EuclideanSpace ℝ (Fin d), (∑ j, ‖u j‖ ^ p) ^ (1 / p) ≤ 1 →
        ∑ j, inner ℝ (w j) (v j) ≤ ∑ j, inner ℝ (u j) (v j)) ∧
    (
      let w : Fin c → EuclideanSpace ℝ (Fin d) := fun j => (-‖v j‖⁻¹) • v j
      (∀ j, ‖w j‖ ≤ 1) ∧
      ∑ j, inner ℝ (w j) (v j) = -(∑ j, ‖v j‖) ∧
      ∀ u : Fin c → EuclideanSpace ℝ (Fin d), (∀ j, ‖u j‖ ≤ 1) →
        ∑ j, inner ℝ (w j) (v j) ≤ ∑ j, inner ℝ (u j) (v j)) ∧
    (∀ jb : Fin c, (∀ k, ‖v k‖ ≤ ‖v jb‖) → (∀ k, ‖v k‖ = ‖v jb‖ → jb ≤ k) →
      let w : Fin c → EuclideanSpace ℝ (Fin d) := fun j => if j = jb then (-‖v jb‖⁻¹) • v jb else 0
      ∑ j, ‖w j‖ ≤ 1 ∧
      ∑ j, inner ℝ (w j) (v j) = -‖v jb‖ ∧
      ∀ u : Fin c → EuclideanSpace ℝ (Fin d), ∑ j, ‖u j‖ ≤ 1 →
        ∑ j, inner ℝ (w j) (v j) ≤ ∑ j, inner ℝ (u j) (v j)) := by sorry

end FoundationsML.MultiClass
