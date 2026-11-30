-- Prove2me | Theorems.hex_2b.hex_49.Thm_FoundationsML_MultiClass_ecoc_sloppy_cover_cardinality
-- name    : FoundationsML.MultiClass.ecoc_sloppy_cover_cardinality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:02:08.75665+00:00
-- url     : https://prove2.me/theorems/2b495894-1d76-4297-8dbd-eb7662bf5da6
-- title:
--   Behavior-complete subclass of size $(en/d)^d$ and sloppy-cover size (Allwein et al., proof of Thm 3)
-- statement:
--   This is the counting step in the proof of Theorem 3 of Allwein, Schapire and Singer (2000), p. 129. It bounds the size of the finite family of averaged classifiers used to build the sloppy cover of the margin functions.
--
--   Let $\mathcal H$ be a class of binary classifiers $Z\to\{0,1\}$ with VC-dimension $d\ge1$, in the sense of Mohri et al., Definition 3.10. Fix $n\ge d$ points $z_1,\dots,z_n\in Z$. In the paper, $Z=X\times\{1,\dots,\ell\}$ and the $n=m\ell$ points are the pairs $(x_i,s)$ formed from a sample of size $m$.
--
--   **Statement.** There is a finite subset $\hat{\mathcal H}\subseteq\mathcal H$ such that:
--   1. $\hat{\mathcal H}$ includes all behaviors of $\mathcal H$ on the points: for every $h\in\mathcal H$ there is $\hat h\in\hat{\mathcal H}$ with $\hat h(z_i)=h(z_i)$ for all $i$;
--   2. $|\hat{\mathcal H}|\le\big(\tfrac{en}{d}\big)^d$;
--   3. consequently, for every $N\in\mathbb N$, $\varepsilon\in\mathbb R$ and $\ell\in\mathbb N$, the number of pairs consisting of a sequence $(\hat h_1,\dots,\hat h_N)\in\hat{\mathcal H}^N$ and an index $i\le\lceil\ln\ell/(2\varepsilon^2)\rceil$ satisfies
--   $$|\hat{\mathcal H}|^N\Big\lceil\frac{\ln\ell}{2\varepsilon^2}\Big\rceil\le\Big(\frac{en}{d}\Big)^{dN}\Big\lceil\frac{\ln\ell}{2\varepsilon^2}\Big\rceil.$$
--
--   With $n=m\ell$, part 3 is the paper's bound $|\hat{\mathcal F}_{N,\varepsilon}|\le(e\ell m/d)^{dN}\,\frac{\ln\ell}{2\varepsilon^2}$ on the size of the sloppy cover. There, $\hat{\mathcal F}_{N,\varepsilon}=\{M_{g,\hat\eta}:g\in C_N,\ \hat\eta\in\mathcal E_\varepsilon\}$ and $C_N$ is the set of unweighted averages of $N$ elements of $\hat{\mathcal H}$.
--
--   **Formalization Note.** VC-dimension is `HasVCDim` and the growth function is `GrowthFunction` from the platform's formalization of Chapter 3 of Mohri et al. The cover is indexed by $\hat{\mathcal H}^N\times\{1,\dots,\lceil\ln\ell/(2\varepsilon^2)\rceil\}$, and its cardinality is written as a product.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 5, proof of Theorem 3, pp. 129-131 ('there exists a subset hat H of H of cardinality (e l m/d)^d that includes all behaviors on S'; '|hat F_{N,eps}| <= (e l m/d)^{dN} ln l/(2 eps^2)')

import Mathlib
import Definitions.hex_a8.hex_bb.Def_FoundationsML_RademacherVC_HasVCDim

open FoundationsML.RademacherVC

namespace FoundationsML.MultiClass

theorem ecoc_sloppy_cover_cardinality {Z : Type*} (H : Set (Z → Bool)) (d : ℕ) (hH : HasVCDim H d) (hd : 0 < d)
    (n : ℕ) (hdn : d ≤ n) (z : Fin n → Z) (N : ℕ) (ε : ℝ) (ℓ : ℕ) :
    ∃ H' : Finset (Z → Bool), (↑H' : Set (Z → Bool)) ⊆ H ∧
      (∀ h ∈ H, ∃ h' ∈ H', ∀ i, h' (z i) = h (z i)) ∧
      (H'.card : ℝ) ≤ (Real.exp 1 * n / d) ^ d ∧
      ((Fintype.card (Fin N → H')) * ⌈Real.log ℓ / (2 * ε ^ 2)⌉₊ : ℝ) ≤
        (Real.exp 1 * n / d) ^ (d * N) * ⌈Real.log ℓ / (2 * ε ^ 2)⌉₊ := by sorry

end FoundationsML.MultiClass
