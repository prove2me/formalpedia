-- Prove2me | Theorems.hex_04.hex_07.Thm_FoundationsML_MultiClass_gaussian_complexity_l1_weighted_hull_identity
-- name    : FoundationsML.MultiClass.gaussian_complexity_l1_weighted_hull_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:48.606426+00:00
-- url     : https://prove2.me/theorems/04073caa-7c0c-5816-b400-7111edfa7a97
-- title:
--   $\mathbb E\|n^{-1}\sum g_i\delta_{X_i}\|_{A\,\mathrm{conv}_s(\mathcal H)}=A\,\mathbb E\|n^{-1}\sum g_i\delta_{X_i}\|_{\mathcal H}$ (Koltchinskii–Panchenko (6.3))
-- statement:
--   This is identity (6.3) in Koltchinskii and Panchenko's proof of Theorem 13, which bounds the Gaussian complexity of feedforward neural networks layer by layer.
--
--   Let $\mathcal H$ be a nonempty class of functions $S\to\mathbb R$ that is uniformly bounded: $|h(x)|\le B$ for all $h\in\mathcal H$ and $x\in S$. Let $A\ge0$, and let
--   $$
--   \mathcal G'=A\,\mathrm{conv}_s(\mathcal H)=\Big\{\sum_{k=1}^mw_kh_k:\ m\ge0,\ h_k\in\mathcal H,\ \sum_{k=1}^m|w_k|\le A\Big\}
--   $$
--   be the class of $\ell_1$-weighted combinations with total weight at most $A$. Fix a sample $X_1,\dots,X_n\in S$.
--
--   1. For every coefficient vector $g\in\mathbb R^n$,
--   $$
--   \sup_{f\in\mathcal G'}\Big|\frac1n\sum_{i=1}^ng_if(X_i)\Big|=A\sup_{h\in\mathcal H}\Big|\frac1n\sum_{i=1}^ng_ih(X_i)\Big| .
--   $$
--   2. Consequently, if $g_1,\dots,g_n$ are i.i.d. standard Gaussian,
--   $$
--   \mathbb E\Big\|\frac1n\sum_{i=1}^ng_i\delta_{X_i}\Big\|_{\mathcal G'}=A\,\mathbb E\Big\|\frac1n\sum_{i=1}^ng_i\delta_{X_i}\Big\|_{\mathcal H}.
--   $$
--
--   In the proof of Theorem 13, $\mathcal H=\mathcal H_{l-1}(A_1,\dots,A_{l-1})$ is the class computed by networks with $l-1$ layers, and $\mathcal G'_l$ is the set of inputs to the sigmoid of a neuron of layer $l$. Combined with Slepian's lemma (6.2) and the union bound (6.1), the identity gives the recursion
--   $$
--   G_n(\mathcal H_l)\le(2L_lA_l+1)\,G_n(\mathcal H_{l-1}).
--   $$
--
--   **Formalization Note** Suprema are `sSup` of real sets; the boundedness hypothesis makes them finite. The paper uses the closed symmetric convex hull; on a finite sample the supremum of a linear functional over the closure equals that over the finite combinations, so the class above gives the same value. The Gaussian expectation is the integral against the product measure $\gamma^{\otimes n}$. No measurability is needed for part 2, because it follows from part 1 pointwise.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, proof of Theorem 13, p. 30, identity (6.3): since G'_l = A_l conv_s(H_{l-1}), E||n^{-1} sum g_i delta_{X_i}||_{G'_l} = A_l E||n^{-1} sum g_i delta_{X_i}||_{H_{l-1}}

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory
theorem gaussian_complexity_l1_weighted_hull_identity {S : Type} (n : ℕ) (X : Fin n → S) (H : Set (S → ℝ)) (hH : H.Nonempty)
    (B : ℝ) (hB : ∀ h ∈ H, ∀ x, |h x| ≤ B) (A : ℝ) (hA : 0 ≤ A) :
    (∀ g : Fin n → ℝ,
      sSup ((fun f : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * f (X i)|) ''
        {f : S → ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (hs : Fin m → S → ℝ),
          (∀ k, hs k ∈ H) ∧ ∑ k, |w k| ≤ A ∧ f = ∑ k, w k • hs k}) =
      A * sSup ((fun h : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * h (X i)|) '' H)) ∧
    (∫ g, sSup ((fun f : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * f (X i)|) ''
        {f : S → ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (hs : Fin m → S → ℝ),
          (∀ k, hs k ∈ H) ∧ ∑ k, |w k| ≤ A ∧ f = ∑ k, w k • hs k})
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      A * ∫ g, sSup ((fun h : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * h (X i)|) '' H)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by sorry

end FoundationsML.MultiClass
