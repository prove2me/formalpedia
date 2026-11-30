-- Prove2me | Theorems.hex_28.hex_64.Thm_FoundationsML_MultiClass_gaussian_complexity_lipschitz_composition_bound
-- name    : FoundationsML.MultiClass.gaussian_complexity_lipschitz_composition_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:17:36.927462+00:00
-- url     : https://prove2.me/theorems/286426e4-4b26-51a4-a09f-79e739ae494a
-- title:
--   Gaussian comparison $\mathbb E\max_t|n^{-1}\sum g_i\sigma(f_t(X_i))|\le2L\,\mathbb E\max_t|n^{-1}\sum g_if_t(X_i)|$ for $\sigma(0)=0$ (corrected KP (6.2))
-- statement:
--   This theorem is a corrected form of the Gaussian comparison step (6.2) in Koltchinskii and Panchenko's proof of Theorem 13 (Gaussian complexity of neural networks), for finite classes.
--
--   Let $\{f_t:t\in T\}$ be a finite nonempty family of functions $S\to\mathbb R$, and let $X_1,\dots,X_n\in S$ ($n\ge1$). Assume the family contains a function vanishing on the sample: $f_{t_0}(X_i)=0$ for all $i$. In the paper this is the empty combination $0\in\mathcal G'_l$. Let $\sigma:\mathbb R\to\mathbb R$ be $L$-Lipschitz with
--   $$
--   \sigma(0)=0 .
--   $$
--   If $g_1,\dots,g_n$ are i.i.d. standard Gaussian, then
--   $$
--   \mathbb E\max_{t\in T}\Big|\frac1n\sum_{i=1}^ng_i\,\sigma(f_t(X_i))\Big|\;\le\;2L\;\mathbb E\max_{t\in T}\Big|\frac1n\sum_{i=1}^ng_i\,f_t(X_i)\Big| .
--   $$
--
--   In the paper's notation this is
--   $$
--   \mathbb E_g\Big\|n^{-1}\sum_ig_i\delta_{X_i}\Big\|_{\mathcal G_l}\le2L_l\,\mathbb E_g\Big\|n^{-1}\sum_ig_i\delta_{X_i}\Big\|_{\mathcal G'_l} .
--   $$
--   The hypothesis $\sigma(0)=0$ cannot be dropped. Without it the left side can be positive while the right side vanishes, see [neural_network_gaussian_complexity_layer_claim](p2m:theorem/c9d0bee4-a3e9-58d8-9dc7-9c04444e9bcc). It holds, for example, for odd sigmoids such as $\tanh$. Combined with the hull identity (6.3) and the union bound (6.1), it yields the layer recursion $G_n(\mathcal H_l)\le(2L_lA_l+1)G_n(\mathcal H_{l-1})$ for networks with sigmoids vanishing at $0$.
--
--   **Formalization Note** The Gaussian expectation is the integral against $\gamma^{\otimes n}$, and the maximum is `Finset.sup'`. The comparison uses the Sudakov–Fernique inequality (platform theorem `HighDimProb.RandomProcesses.sudakov_fernique_finite_dim`), which plays the role of the paper's Slepian lemma.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, proof of Theorem 13, p. 30, (6.2): 'By Slepian's Lemma ... E_g||n^{-1} sum g_i delta_{X_i}||_{G_l} = n^{-1/2} E_g||Z_1||_{G'_l} <= 2 n^{-1/2} E_g||Z_2||_{G'_l} = 2 L_l E_g||n^{-1} sum g_i delta_{X_i}||_{G'_l}' (here with the needed extra hypothesis sigma(0) = 0 and 0 in the class)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Real
theorem gaussian_complexity_lipschitz_composition_bound {S T : Type} [Fintype T] [Nonempty T] (n : ℕ) (hn : 0 < n) (X : Fin n → S)
    (f : T → S → ℝ) (t0 : T) (ht0 : ∀ i, f t0 (X i) = 0) (σ : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hσ0 : σ 0 = 0) (hσL : ∀ u v, |σ u - σ v| ≤ L * |u - v|) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * σ (f t (X i))|)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      2 * L * ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * f t (X i)|)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by sorry

end FoundationsML.MultiClass
