-- Prove2me | Theorems.hex_27.hex_be.Thm_IDPDilation_lemma_25_bookkeeping
-- name    : IDPDilation.lemma_25_bookkeeping
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:58:13.484914+00:00
-- url     : https://prove2.me/theorems/27be3f1c-dde2-5cc8-932e-90c3c917677c
-- title:
--   Lemma 25 of [Lig26]: bookkeeping of the iterated Claim 25.1 decomposition
-- statement:
--   Let $k\ge1$, $N'\ge1$, $N''\ge0$ and $N=N''N'$. Let $c\in\mathbb Z^{m+1}$ with $c_0=kN$, and let $\hat e^{i,j}\in\mathbb Z^{m+1}$, for $i\in[k-1]$ and $j\in[N'']$, be vectors with $\hat e^{i,j}_0=N'$. They are the $\ell=(k-1)N''$ vectors produced by repeated application of Claim 25.1, grouped into $k-1$ blocks of $N''$. Put
--
--   $$c^i=\sum_{j}\hat e^{i,j}\quad(i\in[k-1]),\qquad c^k=c-\sum_{i<k}c^i .$$
--
--   Then:
--
--   1. for every $t<(k-1)N''$, after removing $t$ of the vectors the remaining first coordinate is still large enough to apply Claim 25.1 again: $$c_0-tN'\ge N'' ;$$
--   2. every block satisfies $c^i_0=N$;
--   3. the remainder satisfies $c^k_0=N$;
--   4. $c^1+\dots+c^{k-1}+c^k=c$.
--
--   These are the arithmetic facts needed to turn Claim 25.1 into the decomposition of Lemma 25, where every right-hand side $c\in\{kN\}\times\mathbb Z^m$ is split into $k$ right-hand sides with first coordinate $N$.
--
--   **Formalization Note** The $\ell$ vectors are indexed by pairs (block $i$, position $j$) instead of a single index $1,\dots,\ell$; item 1 is stated for all $t<\ell$, which covers the $i$-th application of the claim with $t=i-1$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, p. 34, end of the proof of Lemma 25: 'Since c_0 = kN and ê^i_0 = N', it is guaranteed that c_0 − ê^1_0 − ··· − ê^{i−1}_0 = k·N''·N' − (i−1)·N' ≥ N'' for i ≤ ℓ. For i ∈ [k−1] choose c^i = ê^{(i−1)·N''+1} + ··· + ê^{i·N''} and choose c^k = c − c^1 − ··· − c^{k−1}. These satisfy c^i_0 = N as required.' (N = N''·N', ℓ = (k−1)·N'').

import Mathlib

namespace IDPDilation

theorem lemma_25_bookkeeping {m k N' N'' : ℕ} (hk : 1 ≤ k) (hN' : 1 ≤ N') (c : Fin (m + 1) → ℤ)
    (hc : c 0 = (k : ℤ) * N'' * N')
    (ehat : Fin (k - 1) → Fin N'' → Fin (m + 1) → ℤ) (he : ∀ i j, ehat i j 0 = N') :
    (∀ t : ℕ, t < (k - 1) * N'' → (N'' : ℤ) ≤ c 0 - (t : ℤ) * N') ∧
    (∀ i, (∑ j, ehat i j) 0 = (N'' : ℤ) * N') ∧
    (c - ∑ i, ∑ j, ehat i j) 0 = (N'' : ℤ) * N' ∧
    (∑ i, ∑ j, ehat i j) + (c - ∑ i, ∑ j, ehat i j) = c := by sorry

end IDPDilation
