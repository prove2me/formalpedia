-- Prove2me | Theorems.hex_1f.hex_3c.Thm_FoundationsML_MultiClass_schatten_norm_worst_case_rademacher_complexity_bounds
-- name    : FoundationsML.MultiClass.schatten_norm_worst_case_rademacher_complexity_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:11:30.742248+00:00
-- url     : https://prove2.me/theorems/1f3c5c1a-a38f-4bc6-aef6-da44bc97e60d
-- title:
--   Worst-case RC of Schatten-$p$ MC-SVM class: $\frac{\Lambda B}{\sqrt{2nc}}\le\mathfrak R_{nc}\le\frac{\Lambda B}{\sqrt{nc}}\cdot(1\text{ or }\min\{c,d\}^{\frac12-\frac1p})$
-- statement:
--   This is Proposition 8 of Lei, Dogan, Zhou and Kloft: two-sided bounds on the worst-case Rademacher complexity of the linear class used for multi-class SVMs with a Schatten-$p$ norm regularizer. It is the Schatten-norm analogue of Proposition 7, and the associated generalization bounds (Corollary 10) follow from it.
--
--   Let $x_1,\dots,x_n\in\mathbb R^d$, $c\ge1$, $p\ge1$, $\Lambda\ge0$, and $B=\max_i\|x_i\|_2$. For $W\in\mathbb R^{d\times c}$ with singular values $\sigma_1(W),\sigma_2(W),\dots$, the Schatten-$p$ norm is $\|W\|_{S_p}=(\sum_k\sigma_k(W)^p)^{1/p}$. For $V\in\mathbb R^{d\times c}$ let $\langle W,V\rangle=\sum_{r,j}W_{rj}V_{rj}$. Let $\tilde\varphi_j(x)\in\mathbb R^{d\times c}$ be the matrix whose $j$-th column is $x$ and whose other columns vanish, so that $\langle W,\tilde\varphi_j(x_i)\rangle=\langle W_{\cdot j},x_i\rangle$. Put $\tilde S=\{\tilde\varphi_j(x_i):i\le n,\ j\le c\}$ and
--   $$
--   \tilde H_{S_p}=\{V\mapsto\langle W,V\rangle:\ \|W\|_{S_p}\le\Lambda\}.
--   $$
--   The worst-case Rademacher complexity over $nc$ points of $\tilde S$ is
--   $$
--   \mathfrak R_{nc}(\tilde H_{S_p})=\max_{V_1,\dots,V_{nc}\in\tilde S}\ \mathbb E_\epsilon\sup_{\|W\|_{S_p}\le\Lambda}\frac1{nc}\sum_{k=1}^{nc}\epsilon_k\langle W,V_k\rangle .
--   $$
--   Then
--   $$
--   \frac{\Lambda B}{\sqrt{2nc}}\ \le\ \mathfrak R_{nc}(\tilde H_{S_p})\ \le\
--   \begin{cases}\dfrac{\Lambda B}{\sqrt{nc}}, & 1\le p\le2,\\[2mm] \dfrac{\Lambda B\,\min\{c,d\}^{\frac12-\frac1p}}{\sqrt{nc}}, & p>2.\end{cases}
--   $$
--
--   For $p\le2$ the complexity decays like $(nc)^{-1/2}$, independently of the number of classes beyond the normalization. For $p>2$ the upper bound is worse by at most the factor $\min\{c,d\}^{1/2-1/p}$.
--
--   **Formalization Note** The squared singular values of $W$ are the eigenvalues of the positive semidefinite matrix $W^\top W$, so $\|W\|_{S_p}$ is written as $(\sum_k\lambda_k(W^\top W)^{p/2})^{1/p}$ with Mathlib's `eigenvalues` of a Hermitian matrix. A choice of $nc$ points of $\tilde S$ is a map $V$ from the slots $\{1..n\}\times\{1..c\}$ to index pairs $(i,j)$. The upper bound is stated for every $V$ and the lower bound for some $V$, which together give the bounds on the maximum. Expectations over signs are averages over all $2^{nc}$ sign vectors.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 4.2, Proposition 8, eqs. (20)-(21), p. 13; proof in Appendix B, eqs. (B.1)-(B.3), pp. 37-38

import Mathlib

namespace FoundationsML.MultiClass

open Finset Matrix
theorem schatten_norm_worst_case_rademacher_complexity_bounds {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (x : Fin n → Fin d → ℝ)
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 ≤ Λ) :
    let B : ℝ := univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => Real.sqrt (∑ r, x i r ^ 2))
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let rad : (Fin n × Fin c → Fin n × Fin c) → ℝ := fun V =>
      (∑ ε : Fin n × Fin c → Bool,
        ⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
          ∑ a, (if ε a then (1 : ℝ) else -1) * ∑ r, W.1 r (V a).2 * x (V a).1 r) /
        2 ^ (n * c) / (n * c)
    (∀ V, rad V ≤ Λ * B / Real.sqrt (n * c) *
        (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p))) ∧
    (∃ V, Λ * B / Real.sqrt (2 * n * c) ≤ rad V) := by sorry

end FoundationsML.MultiClass
