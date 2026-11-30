-- Prove2me | Theorems.hex_10.hex_8d.Thm_IDPDilation_claim_25_1
-- name    : IDPDilation.claim_25_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:34:29.194801+00:00
-- url     : https://prove2.me/theorems/108df09c-6ead-5bdd-ace6-363c62d03639
-- title:
--   Extracting one subsolution of prescribed size $N'$ uniformly in $x$ (Ligthart, Claim 25.1)
-- statement:
--   Let $m,\Delta\in\mathbb Z_{\ge0}$ and let $A\in\mathbb Z^{m\times n}$ be the matrix whose columns are exactly the $n=(2\Delta+1)^m$ vectors of $\{-\Delta,\dots,\Delta\}^m$. Let
--
--   $$B=\begin{bmatrix}\mathbf 1^\top\\ A\end{bmatrix}.$$
--
--   There is a positive integer
--
--   $$N'\le16^{2((m+1)\Delta)^{(m+1)^2}}=2^{(m\Delta)^{O(m^2)}}$$
--
--   with the following property. Put $N''=(m+1)(n+1)N'$. For every $e=(e_0,e_1,\dots,e_m)$ with $e_0\ge N''$ there is $\hat e=(N',\hat e_1,\dots,\hat e_m)\in\{N'\}\times\mathbb Z^m$ such that every $x\in\mathbb Z^n_{\ge0}$ with $Bx=e$ has a subvector $\hat x\in\mathbb Z^n_{\ge0}$ with
--
--   $$\hat x\le x\qquad\text{and}\qquad B\hat x=\hat e .$$
--
--   In words: from any multiset of at least $N''$ vectors of $\{-\Delta,\dots,\Delta\}^m$ with total sum $(e_1,\dots,e_m)$ one can extract a submultiset of exactly $N'$ vectors whose sum $(\hat e_1,\dots,\hat e_m)$ depends only on $e$, not on the multiset. Iterating this extraction proves Lemma 25.
--
--   **Formalization Note** Vectors $x\in\mathbb Z^n_{\ge0}$ are indexed by $\kappa\in\{0,\dots,2\Delta\}^m$, and the column for $\kappa$ is $\kappa-\Delta\mathbf 1$. The first row of $B$ becomes $\sum_\kappa x_\kappa=e_0$, and $\hat e$ is represented by its last $m$ coordinates. The bound on $N'$ is explicit.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, pp. 33–34, Claim 25.1 in the proof of Lemma 25 (N' = 2^{(mΔ)^{O(m^2)}}, N'' = (m+1)(n+1)N', n = (2Δ+1)^m); cited as [Lig26] in the mission source (Lemma 14 / Corollary 15, used for Proposition 11).

import Mathlib

namespace IDPDilation

theorem claim_25_1 (m Δ : ℕ) : ∃ N' : ℕ, 0 < N' ∧ N' ≤ 16 ^ (2 * ((m + 1) * Δ) ^ ((m + 1) ^ 2)) ∧
    ∀ (e0 : ℕ) (e : Fin m → ℤ), (m + 1) * ((2 * Δ + 1) ^ m + 1) * N' ≤ e0 →
      ∃ eh : Fin m → ℤ, ∀ x : (Fin m → Fin (2 * Δ + 1)) → ℕ,
        ∑ κ, x κ = e0 → (∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - Δ) = e i) →
        ∃ xh : (Fin m → Fin (2 * Δ + 1)) → ℕ, (∀ κ, xh κ ≤ x κ) ∧ ∑ κ, xh κ = N' ∧
          ∀ i, ∑ κ, (xh κ : ℤ) * ((κ i : ℤ) - Δ) = eh i := by sorry

end IDPDilation
