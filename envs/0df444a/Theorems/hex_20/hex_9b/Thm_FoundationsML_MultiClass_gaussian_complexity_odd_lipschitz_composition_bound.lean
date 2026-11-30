-- Prove2me | Theorems.hex_20.hex_9b.Thm_FoundationsML_MultiClass_gaussian_complexity_odd_lipschitz_composition_bound
-- name    : FoundationsML.MultiClass.gaussian_complexity_odd_lipschitz_composition_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:25:21.286219+00:00
-- url     : https://prove2.me/theorems/209b8a26-1079-5933-b425-1166176c91c6
-- title:
--   Odd-sigmoid Gaussian comparison $\mathbb E\max_t|n^{-1}\sum g_i\sigma(f_t(X_i))|\le L\,\mathbb E\max_t|n^{-1}\sum g_if_t(X_i)|$
-- statement:
--   This is the Gaussian comparison step behind Koltchinskii and Panchenko's remark that odd sigmoids improve the neural-network factor $\prod_j(2L_jA_j+1)$ of Theorem 13 to $\prod_j(L_jA_j+1)$. For odd sigmoids the comparison holds without the factor $2$.
--
--   Let $\{f_t:t\in T\}$ be a finite nonempty family of functions $S\to\mathbb R$, and let $X_1,\dots,X_n\in S$ ($n\ge1$). Let $\sigma:\mathbb R\to\mathbb R$ be odd, $\sigma(-u)=-\sigma(u)$, and $L$-Lipschitz with $L\ge0$. If $g_1,\dots,g_n$ are i.i.d. standard Gaussian, then
--   $$
--   \mathbb E\max_{t\in T}\Big|\frac1n\sum_{i=1}^ng_i\,\sigma(f_t(X_i))\Big|\;\le\;L\;\mathbb E\max_{t\in T}\Big|\frac1n\sum_{i=1}^ng_i\,f_t(X_i)\Big| .
--   $$
--
--   Compared with the general comparison step (6.2), which needs $\sigma(0)=0$ and a function vanishing on the sample and loses a factor $2$, oddness lets the absolute values be handled at no cost. Examples are $\tanh$ and $u\mapsto u/(1+|u|)$.
--
--   **Formalization Note** The Gaussian expectation is the integral against $\gamma^{\otimes n}$, and the maximum is `Finset.sup'`. The proof uses the platform's Sudakov–Fernique inequality `HighDimProb.RandomProcesses.sudakov_fernique_finite_dim`.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, Remark after Theorem 13, p. 30: 'If the sigmoids are odd functions, the same factor in the case of general feedforward architecture of the network becomes prod_{j=1}^l (L_j A_j + 1)' -- the comparison step (6.2) without the factor 2

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Real
theorem gaussian_complexity_odd_lipschitz_composition_bound {S T : Type} [Fintype T] [Nonempty T] (n : ℕ) (hn : 0 < n) (X : Fin n → S)
    (f : T → S → ℝ) (σ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hodd : ∀ u, σ (-u) = -σ u)
    (hσL : ∀ u v, |σ u - σ v| ≤ L * |u - v|) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * σ (f t (X i))|)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      L * ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * f t (X i)|)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by sorry

end FoundationsML.MultiClass
