-- Prove2me | Theorems.hex_39.hex_d1.Thm_IDPDilation_claim_25_1_heavy_multiplier
-- name    : IDPDilation.claim_25_1_heavy_multiplier
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:55:51.884158+00:00
-- url     : https://prove2.me/theorems/39d12399-d9d9-5aae-84b6-dc00d7288ea5
-- title:
--   Claim 25.1 of [Lig26]: some conic multiplier is at least $n+1$
-- statement:
--   Let $m,n\in\mathbb Z_{\ge0}$, let $\ell\le m+1$, let $N'>0$ and let $\lambda_1,\dots,\lambda_\ell\ge0$ be real numbers with
--
--   $$(m+1)(n+1)\,N'\le N'\sum_{i=1}^{\ell}\lambda_i .$$
--
--   Then there is an index $i^*$ with
--
--   $$\lambda_{i^*}\ge n+1 .$$
--
--   In the proof of Claim 25.1 of [Lig26] the vector $e$ has first coordinate $e_0\ge N''=(m+1)(n+1)N'$. It is written as $e=\sum_i\lambda_iw^i$, where Carathéodory's theorem gives at most $\ell\le m+1$ generators $w^i$, each with first coordinate $w^i_0=N'$. Comparing first coordinates gives the hypothesis above. A multiplier $\lambda_{i^*}\ge n+1$ is what lets the integer solution $\hat x\le x$ with $B\hat x=w^{i^*}$ be carved out of any $x$.
--
--   **Formalization Note** The multipliers are indexed by `Fin ℓ`. The case $\ell=0$ is excluded automatically, because the hypothesis then forces $(m+1)(n+1)N'\le0$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, pp. 33-34, proof of Claim 25.1: 'e = Σ_{i∈[ℓ]} λ_i · w^i. Since (m + 1) · (n + 1) · N' = N'' ≤ e_0 = Σ_{i∈[ℓ]} λ_i · w^i_0 = N' · Σ_{i∈[ℓ]} λ_i, there must exist an i* ∈ [ℓ] for which λ_{i*} ≥ n + 1.' (with ℓ ≤ m + 1 by Carathéodory).

import Mathlib

namespace IDPDilation

theorem claim_25_1_heavy_multiplier {m n ℓ : ℕ} (hℓ : ℓ ≤ m + 1) (N' : ℝ) (hN : 0 < N')
    (lam : Fin ℓ → ℝ) (hl : ∀ i, 0 ≤ lam i)
    (he : ((m : ℝ) + 1) * ((n : ℝ) + 1) * N' ≤ N' * ∑ i, lam i) :
    ∃ i, (n : ℝ) + 1 ≤ lam i := by sorry

end IDPDilation
