-- Prove2me | Theorems.hex_0b.hex_06.Thm_FoundationsML_MultiClass_neural_network_weight_shell_properties
-- name    : FoundationsML.MultiClass.neural_network_weight_shell_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:42:38.233358+00:00
-- url     : https://prove2.me/theorems/0b064e02-f8ce-45ce-9cdb-89f4a61a8d99
-- title:
--   Dyadic weight shells $\Delta_k$: partition, $W\le2^k$, $\log(|k|+1)\le\log(2+|\log_2W|)$, $2L2^k+1\le8LW+1$ (Koltchinskii–Panchenko, proof of Thm 14)
-- statement:
--   This theorem records the properties of the dyadic weight shells used in Koltchinskii and Panchenko's proof of Theorem 14 (margin bounds for neural networks of arbitrary depth). It also shows that one of the claimed implications needs a larger constant.
--
--   For $k\in\mathbb Z\setminus\{0\}$ define the shells
--   $$
--   \Delta_k=[2^{k-1},2^k)\quad(k\ne0,1),\qquad\Delta_1=[1/2,2).
--   $$
--   In the proof, $W_j(f)$ is the largest $\ell_1$-norm of a weight vector in layer $j$ of the network $f$, floored at $b_j$. The proof splits networks according to the shells $\Delta_{k_j}$ containing the $W_j(f)$. Then:
--
--   1. **(partition)** every $W>0$ lies in some $\Delta_k$ with $k\ne0$;
--   2. for $k\ne0$ and $W\in\Delta_k$:
--      - $0<W\le2^k$, so the layer-$j$ weights obey the constraint $\|w\|_{\ell_1}\le A_j=2^{k_j}$ of Theorem 13;
--      - $\log(|k|+1)\le\log\big(2+|\log_2W|\big)$, which gives $\Gamma_\alpha(f)\ge\sum_j\sqrt{\frac\alpha2\log(|k_j|+1)}$;
--      - for every $L\ge0$, $2L\,2^k+1\le8LW+1$;
--      - if moreover $k\ne1$, then $2L\,2^k+1\le4LW+1$;
--   3. **(the printed constant fails on $\Delta_1$)** it is not true that $2L\,2^k+1\le4LW+1$ for all $k\ne0$, $W\in\Delta_k$ and $L\ge0$. For example $k=1$, $W=1/2$, $L=1$ gives $5>3$.
--
--   The paper asserts that $W_j(f)\in\Delta_{k_j}$ implies $\Lambda(f)=\prod_j(4L_jW_j(f)+1)\ge\prod_j(2L_j2^{k_j}+1)$. Item 3 shows that this fails when some $W_j(f)\in[1/2,1)$. Item 2 shows that it holds with $\Lambda$ replaced by $\prod_j(8L_jW_j(f)+1)$, or with the original $\Lambda$ whenever no $k_j$ equals $1$. With that change, the proof of Theorem 14 goes through unchanged.
--
--   **Formalization Note** The shells are given as a function $\Delta:\mathbb Z\to\mathcal P(\mathbb R)$ characterized by the displayed formula, with integer powers $2^k$ (`zpow`); its value at $k=0$ is never used.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, definitions of W_k(f), Lambda(f) = prod (4 L_k W_k(f) + 1), Gamma_alpha(f) (p. 30) and proof of Theorem 14, p. 31: Delta_k := [2^{k-1}, 2^k) for k != 0,1, [1/2, 2) for k = 1; 'The conditions l(f) = l and W_j(f) in Delta_{k_j} easily imply that Lambda(f) >= prod (2 L_j 2^{k_j} + 1), Gamma_alpha(f) >= sum sqrt(alpha/2 log(|k_j|+1)) and also that f in H_l(2^{k_1},...,2^{k_l})'

import Mathlib

namespace FoundationsML.MultiClass

open Real
theorem neural_network_weight_shell_properties (Δ : ℤ → Set ℝ)
    (hΔ : ∀ k, Δ k = if k = 1 then Set.Ico (1 / 2) 2 else Set.Ico ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k)) :
    (∀ W : ℝ, 0 < W → ∃ k : ℤ, k ≠ 0 ∧ W ∈ Δ k) ∧
    (∀ (k : ℤ) (W : ℝ), k ≠ 0 → W ∈ Δ k →
      0 < W ∧ W ≤ (2 : ℝ) ^ k ∧
      Real.log (|(k : ℝ)| + 1) ≤ Real.log (2 + |Real.logb 2 W|) ∧
      (∀ L : ℝ, 0 ≤ L → 2 * L * (2 : ℝ) ^ k + 1 ≤ 8 * L * W + 1) ∧
      (k ≠ 1 → ∀ L : ℝ, 0 ≤ L → 2 * L * (2 : ℝ) ^ k + 1 ≤ 4 * L * W + 1)) ∧
    ¬ (∀ (k : ℤ) (W L : ℝ), k ≠ 0 → W ∈ Δ k → 0 ≤ L →
      2 * L * (2 : ℝ) ^ k + 1 ≤ 4 * L * W + 1) := by sorry

end FoundationsML.MultiClass
