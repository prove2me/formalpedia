-- Prove2me | Theorems.hex_3f.hex_50.Thm_FoundationsML_MultiClass_schatten_norm_ge_max_column_norm
-- name    : FoundationsML.MultiClass.schatten_norm_ge_max_column_norm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:01.867146+00:00
-- url     : https://prove2.me/theorems/3f5081eb-e6d6-5a49-b192-a7169ff4ed10
-- title:
--   $\|W\|_{2,\infty}\le\|W\|_{S_p}$ and $\hat B\le\Lambda\max_i\|x_i\|_2$ on the Schatten-$p$ ball
-- statement:
--   This is the norm comparison used in the proof of Corollary 10 of Lei, Dogan, Zhou and Kloft. It identifies the constant $\hat B$ that enters the worst-case Rademacher bound of Theorem 6 for Schatten-$p$ norm regularized multi-class SVMs.
--
--   Let $W=(w_1,\dots,w_c)\in\mathbb R^{d\times c}$ have columns $w_j\in\mathbb R^d$, and let $p\ge1$. Write $\lambda_1,\dots,\lambda_c\ge0$ for the eigenvalues of $W^\top W$, so that the Schatten-$p$ norm of $W$ is
--   $$
--   \|W\|_{S_p}=\Big(\sum_{k=1}^c\lambda_k^{p/2}\Big)^{1/p}.
--   $$
--   Then:
--
--   1. every column satisfies $\|w_j\|_2\le\|W\|_{S_p}$, that is, $\|W\|_{2,\infty}=\max_j\|w_j\|_2\le\|W\|_{S_p}$;
--   2. consequently, if $\|W\|_{S_p}\le\Lambda$, then for every class $j$ and every $x\in\mathbb R^d$,
--   $$
--   |\langle w_j,x\rangle|\le\Lambda\,\|x\|_2 .
--   $$
--
--   Taking the supremum over the Schatten ball and the maximum over the sample, the second item gives eq. (61) of the paper,
--   $$
--   \hat B=\max_{i}\|x_i\|_2\sup_{\|W\|_{S_p}\le\Lambda}\|W\|_{2,\infty}\le\Lambda\max_i\|x_i\|_2 ,
--   $$
--   which turns Theorem 6 into the explicit bound of Corollary 10.
--
--   **Formalization Note** The eigenvalues are Mathlib's eigenvalues of the Hermitian matrix $W^{\mathsf H}W$, matching the definition of the Schatten norm used in the platform theorem `schatten_norm_worst_case_rademacher_complexity_bounds` (Proposition 8). The bound holds for every $p\ge1$, without separating the cases $p\le2$ and $p>2$ as the paper does.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 6.2, Proof of Corollary 10, inequality ||W||_{S_p} >= ||W||_{2,inf} (pp. 31-32) and eq. (61), p. 32

import Mathlib

namespace FoundationsML.MultiClass

open Finset Matrix
theorem schatten_norm_ge_max_column_norm {d c : ℕ} (p : ℝ) (hp : 1 ≤ p) (W : Matrix (Fin d) (Fin c) ℝ) :
    let sch : ℝ := (∑ k, (isHermitian_conjTranspose_mul_self W).eigenvalues k ^ (p / 2)) ^ (1 / p)
    (∀ j : Fin c, Real.sqrt (∑ r, W r j ^ 2) ≤ sch) ∧
    (∀ Λ : ℝ, sch ≤ Λ → ∀ (j : Fin c) (x : Fin d → ℝ),
      |∑ r, W r j * x r| ≤ Λ * Real.sqrt (∑ r, x r ^ 2)) := by sorry

end FoundationsML.MultiClass
