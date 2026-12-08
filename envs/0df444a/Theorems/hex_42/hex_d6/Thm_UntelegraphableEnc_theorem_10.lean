-- Prove2me | Theorems.hex_42.hex_d6.Thm_UntelegraphableEnc_theorem_10
-- name    : UntelegraphableEnc.theorem_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:02:35.037834+00:00
-- url     : https://prove2.me/theorems/42d682a5-85cc-5cce-89ea-24e05fa4cbc4
-- title:
--   Theorem 10 — UE cloning values approach the telegraphing value: c^N_{1→s}(Q) ≤ c^N_{1→1}(Q|ℳ) + 3ηd(log d/(N²s))^{1/3}
-- statement:
--   **Theorem 10.** Let $\mathcal Q=(M,K,\pi,H,\{\sigma^k_m\})$ be a QECM, and suppose $\eta\ge\int_K\|\sigma^k_m\|\,d\pi(k)$ for all $m\in M$. Then, writing $d=\dim H$,
--   $$c^N_{1\to s}(\mathcal Q)\le c^N_{1\to1}(\mathcal Q|\mathcal M)+3\eta d\Big(\frac{\log d}{N^2s}\Big)^{1/3}$$
--   for all $1\le N\le|M|$ and $s\ge1$. Here $\|\cdot\|$ is the operator norm, $\log=\log_2$, $c^N_{1\to s}(\mathcal Q)$ is the value over all channels (receivers of any finite dimension), and no correctness is assumed.
--
--   Differences from the source:
--   - encoding: $N\in\mathbb N$ → $1\le N\le|M|$; reason: an $N$-message attack needs $N$ messages of $M$ and $1/N$ needs $N\ge1$; for other $N$ the value is undefined
--   - encoding: $s\in\mathbb N$ → $s\ge1$; reason: with no receiver the bound's $(\log d/(N^2s))^{1/3}$ is undefined
--   - encoding: $\log$ → $\log_2$ (`Real.logb 2`); reason: Section 2 (p. 7) fixes $\log$ as the binary logarithm
--   - reading: ℳ, "the set of all measurement channels" (not defined further) → channels $\Phi(\rho)=\sum_x\operatorname{Tr}[P_x\rho]\,|x\rangle\langle x|$ for a POVM $\{P_x\}$ indexed by a product orthonormal basis $|x\rangle=W_0|x_0\rangle\otimes\cdots\otimes W_{s-1}|x_{s-1}\rangle$ of the receivers' space; reason: the form used in the converse of Lemma 1 (p. 11); a product basis so that every receiver holds a classical outcome
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Theorem 10, p. 23

import Mathlib
import Definitions.hex_da.hex_8c.Def_UntelegraphableEnc_QECM

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Theorem 10** (arXiv:2510.00903v1, Theorem 10, p. 23). Let `Q = (M, K, π, H, {σ^k_m})` be a
QECM, and suppose `η ≥ ∫_K ‖σ^k_m‖ dπ(k)` for all `m ∈ M`. Then, writing `d = dim H`,
`c^N_{1→s}(Q) ≤ c^N_{1→1}(Q|ℳ) + 3ηd (log d/(N²s))^{1/3}`.

`‖·‖` is the operator norm, `log = log₂`, `c^N_{1→s}(Q)` is the value over all channels, and
`1 ≤ N ≤ |M|`, `s ≥ 1`. No correctness is assumed. -/
theorem theorem_10 (Q : QECM) (hQ : IsQECM Q) (η : ℝ)
    (hη : ∀ m : Q.M, ∫ k, opNorm (Q.σ k m) ∂Q.π ≤ η)
    (N s : ℕ) (hN1 : 1 ≤ N) (hN : N ≤ Fintype.card Q.M) (hs : 1 ≤ s) :
    cloningValue Q N 1 s allChannels ≤
      cloningValue Q N 1 1 measChannels +
        3 * η * (Fintype.card Q.ι : ℝ) *
          (Real.logb 2 (Fintype.card Q.ι) / ((N : ℝ) ^ 2 * s)) ^ (1 / 3 : ℝ) := by sorry

end UntelegraphableEnc
