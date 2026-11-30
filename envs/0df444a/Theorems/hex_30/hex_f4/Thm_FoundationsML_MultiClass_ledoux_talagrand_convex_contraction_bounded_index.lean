-- Prove2me | Theorems.hex_30.hex_f4.Thm_FoundationsML_MultiClass_ledoux_talagrand_convex_contraction_bounded_index
-- name    : FoundationsML.MultiClass.ledoux_talagrand_convex_contraction_bounded_index
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:06:28.831444+00:00
-- url     : https://prove2.me/theorems/30f45970-30d6-584b-907d-0fdeea25d9c6
-- title:
--   Ledoux–Talagrand Thm 4.12 for bounded $T\subseteq\mathbb R^n$: $\mathbb EG(\sup_T\sum\varepsilon_i\varphi_i(t_i))\le\mathbb EG(\sup_T\sum\varepsilon_it_i)$
-- statement:
--   This is the comparison theorem of Ledoux and Talagrand (Theorem 4.12) for an arbitrary bounded index set, with genuine suprema, in the form used by Koltchinskii and Panchenko in the proof of their Lemma 2.
--
--   Let $T\subseteq\mathbb R^n$ be a nonempty bounded set. Let $\varphi_1,\dots,\varphi_n:\mathbb R\to\mathbb R$ be contractions vanishing at the origin,
--   $$
--   |\varphi_i(a)-\varphi_i(b)|\le|a-b|,\qquad\varphi_i(0)=0,
--   $$
--   and let $G:\mathbb R\to\mathbb R$ be convex and non-decreasing. If $\varepsilon_1,\dots,\varepsilon_n$ are independent Rademacher signs, then
--   $$
--   \mathbb E\,G\Big(\sup_{t\in T}\sum_{i=1}^n\varepsilon_i\varphi_i(t_i)\Big)\le\mathbb E\,G\Big(\sup_{t\in T}\sum_{i=1}^n\varepsilon_it_i\Big).
--   $$
--
--   This is the general form of the contraction principle for Rademacher processes. It extends the finite-index version on the platform, [ledoux_talagrand_convex_contraction_comparison](p2m:theorem/34eb8135-68b6-59de-8270-a6aff55f248c), to infinite classes such as the restrictions of a function class to a sample.
--
--   **Formalization Note** The expectation over the signs is the average over all $s\in\{\mathrm{true},\mathrm{false}\}^n$, with $\varepsilon_i=1$ if $s_i$ is true and $-1$ otherwise. The suprema are `⨆ t : T`; boundedness of $T$ makes them finite.
-- source:
--   Ledoux and Talagrand, Probability in Banach Spaces, Springer 1991, Theorem 4.12 (T a bounded subset of R^N), pp. 112-113; as used in Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002), https://arxiv.org/abs/math/0405343, proof of Lemma 2, p. 23

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem ledoux_talagrand_convex_contraction_bounded_index {n : ℕ} (T : Set (Fin n → ℝ)) (hT : Bornology.IsBounded T) (hne : T.Nonempty)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ |a - b|) (hφ0 : ∀ i, φ i 0 = 0)
    (G : ℝ → ℝ) (hc : ConvexOn ℝ Set.univ G) (hm : Monotone G) :
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        G (⨆ t : T, ∑ i, (if s i then 1 else -1) * φ i ((t : Fin n → ℝ) i)) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        G (⨆ t : T, ∑ i, (if s i then 1 else -1) * (t : Fin n → ℝ) i) := by sorry

end FoundationsML.MultiClass
