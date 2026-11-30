-- Prove2me | Theorems.hex_34.hex_eb.Thm_FoundationsML_MultiClass_ledoux_talagrand_convex_contraction_comparison
-- name    : FoundationsML.MultiClass.ledoux_talagrand_convex_contraction_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:45:28.266144+00:00
-- url     : https://prove2.me/theorems/34eb8135-68b6-59de-8270-a6aff55f248c
-- title:
--   Ledoux–Talagrand comparison: $\mathbb E\,G(\sup_T\sum\varepsilon_i\varphi_i(t_i))\le\mathbb E\,G(\sup_T\sum\varepsilon_it_i)$ for convex nondecreasing $G$
-- statement:
--   This is the Ledoux–Talagrand comparison inequality for Rademacher processes under contractions and a convex nondecreasing function, in the form quoted by Koltchinskii and Panchenko in the proof of their multiclass Lemma 2.
--
--   Let $T=\{t^{(j)}:j\in J\}\subset\mathbb R^n$ be a finite nonempty set of vectors, and let $\varphi_1,\dots,\varphi_n:\mathbb R\to\mathbb R$ be contractions vanishing at the origin:
--
--   $$
--   |\varphi_i(a)-\varphi_i(b)|\le|a-b|,\qquad \varphi_i(0)=0 .
--   $$
--
--   Let $G:\mathbb R\to\mathbb R$ be convex and nondecreasing, and let $\varepsilon_1,\dots,\varepsilon_n$ be independent Rademacher signs. Then
--
--   $$
--   \mathbb E\,G\Bigl(\sup_{t\in T}\sum_{i=1}^n\varepsilon_i\,\varphi_i(t_i)\Bigr)\ \le\ \mathbb E\,G\Bigl(\sup_{t\in T}\sum_{i=1}^n\varepsilon_i\,t_i\Bigr).
--   $$
--
--   With $G(x)=x$ this is the usual contraction (Talagrand) lemma for Rademacher complexities. With $G(x)=x_+$ and $\varphi_i(x)=|x|$ it is the step Koltchinskii and Panchenko use to bound the Rademacher complexity of maxima $\max(h_1,\dots,h_l)$ of functions from a class. Other convex $G$, such as $e^{\lambda x}$, yield moment and tail comparisons.
--
--   **Formalization Note** The expectation over $\varepsilon\in\{-1,1\}^n$ is written as the average $2^{-n}\sum_{s\in\{0,1\}^n}$ with $\varepsilon_i=1$ if $s_i$ is true and $-1$ otherwise. $T$ is indexed by a finite nonempty type, and the supremum is `Finset.sup'`. Convexity is `ConvexOn ℝ univ G` and monotonicity is `Monotone G`.
-- source:
--   Ledoux and Talagrand, Probability in Banach Spaces, Springer 1991, Theorem 4.12 and its proof, pp. 112-113; statement as quoted in Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1):1-50, 2002, https://arxiv.org/abs/math/0405343, proof of Lemma 2, p. 23

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem ledoux_talagrand_convex_contraction_comparison {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → Fin n → ℝ)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ |a - b|) (hφ0 : ∀ i, φ i 0 = 0)
    (G : ℝ → ℝ) (hc : ConvexOn ℝ Set.univ G) (hm : Monotone G) :
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        G (univ.sup' univ_nonempty fun j => ∑ i, (if s i then 1 else -1) * φ i (t j i)) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        G (univ.sup' univ_nonempty fun j => ∑ i, (if s i then 1 else -1) * t j i) := by sorry

end FoundationsML.MultiClass
