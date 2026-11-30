-- Prove2me | Theorems.hex_26.hex_e8.Thm_IDPDilation_lemma_14_rounded_errors
-- name    : IDPDilation.lemma_14_rounded_errors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:20:03.237031+00:00
-- url     : https://prove2.me/theorems/26e87a3d-494c-4a8d-9ef7-05b7b145bda6
-- title:
--   Lemma 14 of [Lig26]: rounded error vectors $\lfloor e\rfloor=e+p$
-- statement:
--   Let $\ell\ge1$, $v\in\mathbb Z^r$, $U\in\mathbb Z$, and put
--
--   $$p=\Big\lfloor-\tfrac1\ell v\Big\rfloor+\tfrac1\ell v\in\mathbb R^r$$
--
--   (floors taken coordinatewise). For an integer vector $w\in\mathbb Z^r$ write $e=w-\tfrac1\ell v$ for its error vector. Then:
--
--   1. $\lfloor e\rfloor=e+p$;
--   2. if $\|e\|_\infty\le U$, then also $\|\lfloor e\rfloor\|_\infty\le U$;
--   3. for any finite family $(w^l)_{l\in L}$ of integer vectors with error vectors $e^l=w^l-\tfrac1\ell v$, $$\sum_{l\in L}w^l=\sum_{l\in L}\lfloor e^l\rfloor-|L|\Big\lfloor-\tfrac1\ell v\Big\rfloor .$$
--
--   These identities drive the proof of Lemma 14 of [Lig26]. The rounded error vectors $\lfloor e^l_i\rfloor$ take only finitely many values $z\in\{-U,\dots,U\}^r$, which allows Lemma 25 to be applied to their multiplicities. Identity 3 with $|L_j|=N'$ shows that each part $L_j$ of the resulting partition sums to $v^j=q^j-N'\lfloor-\tfrac1\ell v\rfloor$, the same for every brick $i$.
--
--   **Formalization Note** All statements are coordinatewise; the family in item 3 is indexed by a `Finset` of an arbitrary type.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, pp. 34-35, proof of Lemma 14: 'denote p = ⌊−(1/ℓ) v⌋ + (1/ℓ) v ... the error vectors e^l_i = w^l_i − (1/ℓ) v are bounded by ∥e^l_i∥∞ ≤ U ... Note that ⌊e^l_i⌋ = e^l_i + p and that ⌊e^l_i⌋ is also bounded by U in the ℓ∞-norm because w^l_i and U are both integral. ... Σ_{l∈L_j} w^l_i = Σ_{l∈L_j} (⌊e^l_i⌋ − p + (1/ℓ)v) = q^j + N'·(−p + (1/ℓ)v) = v^j', with v^j = q^j − N'⌊−(1/ℓ)v⌋.

import Mathlib

namespace IDPDilation

theorem lemma_14_rounded_errors {r : ℕ} {ι : Type} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (v : Fin r → ℤ) (U : ℤ) :
    (∀ w : Fin r → ℤ, ∀ c, ((⌊(w c : ℝ) - (v c : ℝ) / ℓ⌋ : ℤ) : ℝ) =
        ((w c : ℝ) - (v c : ℝ) / ℓ) + ((⌊-(v c : ℝ) / ℓ⌋ : ℝ) + (v c : ℝ) / ℓ)) ∧
    (∀ w : Fin r → ℤ, (∀ c, |(w c : ℝ) - (v c : ℝ) / ℓ| ≤ U) →
        ∀ c, |⌊(w c : ℝ) - (v c : ℝ) / ℓ⌋| ≤ U) ∧
    (∀ (L : Finset ι) (w : ι → Fin r → ℤ) (c : Fin r),
        ∑ l ∈ L, w l c = ∑ l ∈ L, ⌊(w l c : ℝ) - (v c : ℝ) / ℓ⌋ - (L.card : ℤ) * ⌊-(v c : ℝ) / ℓ⌋) := by sorry

end IDPDilation
