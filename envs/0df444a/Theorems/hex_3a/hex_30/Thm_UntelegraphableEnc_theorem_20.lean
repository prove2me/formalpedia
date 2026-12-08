-- Prove2me | Theorems.hex_3a.hex_30.Thm_UntelegraphableEnc_theorem_20
-- name    : UntelegraphableEnc.theorem_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:09.460124+00:00
-- url     : https://prove2.me/theorems/3a30a366-0ffd-5ab4-a595-2a8619b6501f
-- title:
--   Theorem 20 — t-copy approximate minimality: c^N_{t→s}(Q_{r,n}|F) ≤ c^N_{t→s}(Q|F) + 7t²ε
-- statement:
--   **Theorem 20.** Let $\mathcal Q=(M,K,\pi,H,\{\sigma^k_m\})$ be a correct QECM, let $\varepsilon>0$ such that $\int\|\sigma^k_m\|\,d\pi(k)\le\varepsilon$ for each $m$, and let $\mathcal F$ be a class of channels that is closed under $\Phi\mapsto\Phi(V\cdot V^*)$ for every isometry $V$. Then for $r=\dim H-|M|+1$ and $n=|M|$,
--   $$c^N_{t\to s}(\mathcal Q_{r,n}|\mathcal F)\le c^N_{t\to s}(\mathcal Q|\mathcal F)+7t^2\varepsilon$$
--   for all $1\le N\le|M|$ and all $t,s$; $\|\cdot\|$ is the operator norm.
--
--   Differences from the source:
--   - encoding: a class $\mathcal F$ of channels → a predicate on linear maps from $B(\mathbb C^X)$ ($X$ any finite type) to $B(B_0\otimes\cdots\otimes B_{s-1})$, closure under $\Phi\mapsto\Phi(V\cdot V^*)$ for every isometry $V:\mathbb C^X\to\mathbb C^Y$; reason: the closure property relates channels with different input spaces, so the class must range over all of them; the class of all channels and $\mathcal M$ are instances
--   - encoding: $r=\dim H-|M|+1$ → the natural number $\dim H+1-|M|$; reason: correctness forces $|M|\le\dim H$, so no truncation occurs
--   - encoding: $N\in\mathbb N$ → $1\le N\le|M|$; reason: an $N$-message attack needs $N$ messages of $M$ and $1/N$ needs $N\ge1$; for other $N$ the value is undefined
--   - reading: correctness: $\int_K\operatorname{Tr}(P^k_m\sigma^k_m)\,d\pi(k)\ge1-\varepsilon$ → the same, with the integrand required to be integrable; reason: so that the integral is the Lebesgue integral the paper writes; a non-integrable integrand gives no meaningful bound
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Theorem 20, p. 33

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Theorem 20** (arXiv:2510.00903v1, Theorem 20, p. 33). Let `Q = (M, K, π, H, {σ^k_m})` be a
correct QECM, let `ε > 0` such that `∫ ‖σ^k_m‖ dπ(k) ≤ ε` for each `m`, and let `F` be a class of
channels that is closed under `Φ ↦ Φ(V · V*)` for every isometry `V`. Then for `r = dim H − |M| + 1`
and `n = |M|`, `c^N_{t→s}(Q_{r,n}|F) ≤ c^N_{t→s}(Q|F) + 7t²ε`.

`‖·‖` is the operator norm; `1 ≤ N ≤ |M|`, any `t`, `s`. -/
theorem theorem_20 (Q : QECM) (hQ : IsQECM Q) (hcorr : IsCorrect Q) (ε : ℝ) (hε : 0 < ε)
    (hσ : ∀ m : Q.M, ∫ k, opNorm (Q.σ k m) ∂Q.π ≤ ε) (F : ChannelClass) (hF : IsometryClosed F)
    (N t s : ℕ) (hN1 : 1 ≤ N) (hN : N ≤ Fintype.card Q.M) :
    cloningValue (haarQECM (Fintype.card Q.ι + 1 - Fintype.card Q.M) (Fintype.card Q.M)) N t s F ≤
      cloningValue Q N t s F + 7 * (t : ℝ) ^ 2 * ε := by sorry

end UntelegraphableEnc
