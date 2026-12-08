-- Prove2me | Theorems.hex_42.hex_61.Thm_UntelegraphableEnc_theorem_19
-- name    : UntelegraphableEnc.theorem_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:08.684161+00:00
-- url     : https://prove2.me/theorems/4261518b-a240-57ef-a4b7-d8771a486e6c
-- title:
--   Theorem 19 — one-copy minimality of the Haar scheme: c^N_{1→s}(Q_{r,n}|F) ≤ c^N_{1→s}(Q|F) for isometry-closed F
-- statement:
--   **Theorem 19.** Let $\mathcal Q=(M,K,\pi,H,\{\sigma^k_m\})$ be a correct QECM and let $\mathcal F$ be a class of channels that is closed under $\Phi\mapsto\Phi(V\cdot V^*)$ for every isometry $V$. Then for $r=\dim H-|M|+1$ and $n=|M|$,
--   $$c^N_{1\to s}(\mathcal Q_{r,n}|\mathcal F)\le c^N_{1\to s}(\mathcal Q|\mathcal F)$$
--   for all $1\le N\le|M|$ and all $s$. (Correctness forces $|M|\le\dim H$, so $r\ge1$.)
--
--   Differences from the source:
--   - encoding: a class $\mathcal F$ of channels → a predicate on linear maps from $B(\mathbb C^X)$ ($X$ any finite type) to $B(B_0\otimes\cdots\otimes B_{s-1})$, closure under $\Phi\mapsto\Phi(V\cdot V^*)$ for every isometry $V:\mathbb C^X\to\mathbb C^Y$; reason: the closure property relates channels with different input spaces, so the class must range over all of them; the class of all channels and $\mathcal M$ are instances
--   - encoding: $r=\dim H-|M|+1$ → the natural number $\dim H+1-|M|$; reason: correctness forces $|M|\le\dim H$, so no truncation occurs
--   - encoding: $N\in\mathbb N$ → $1\le N\le|M|$; reason: an $N$-message attack needs $N$ messages of $M$ and $1/N$ needs $N\ge1$; for other $N$ the value is undefined
--   - reading: correctness: $\int_K\operatorname{Tr}(P^k_m\sigma^k_m)\,d\pi(k)\ge1-\varepsilon$ → the same, with the integrand required to be integrable; reason: so that the integral is the Lebesgue integral the paper writes; a non-integrable integrand gives no meaningful bound
--   - encoding: messages of $\mathcal Q$ identified with $[n]$ → no identification; reason: an $N$-message value depends only on $N$, not on the labels of the messages
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Theorem 19, p. 31

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Theorem 19** (arXiv:2510.00903v1, Theorem 19, p. 31). Let `Q = (M, K, π, H, {σ^k_m})` be a
correct QECM and let `F` be a class of channels that is closed under `Φ ↦ Φ(V · V*)` for every
isometry `V`. Then for `r = dim H − |M| + 1` and `n = |M|`, `c^N_{1→s}(Q_{r,n}|F) ≤ c^N_{1→s}(Q|F)`.

`1 ≤ N ≤ |M|`, any `s`; correctness gives `|M| ≤ dim H`, so `r ≥ 1`. -/
theorem theorem_19 (Q : QECM) (hQ : IsQECM Q) (hcorr : IsCorrect Q) (F : ChannelClass)
    (hF : IsometryClosed F) (N s : ℕ) (hN1 : 1 ≤ N) (hN : N ≤ Fintype.card Q.M) :
    cloningValue (haarQECM (Fintype.card Q.ι + 1 - Fintype.card Q.M) (Fintype.card Q.M)) N 1 s F ≤
      cloningValue Q N 1 s F := by sorry

end UntelegraphableEnc
