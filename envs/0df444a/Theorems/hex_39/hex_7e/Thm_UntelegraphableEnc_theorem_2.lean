-- Prove2me | Theorems.hex_39.hex_7e.Thm_UntelegraphableEnc_theorem_2
-- name    : UntelegraphableEnc.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:04.767306+00:00
-- url     : https://prove2.me/theorems/397e8c81-7a8a-52e4-92be-52d348d2beb9
-- title:
--   Theorem 2 — one-copy security of the Haar encryption of a bit: c²_{1→1}(Q_{d/2,2}|ℳ) ≤ 1/2 + 1/(2√(d+1)), strong
-- statement:
--   **Theorem 2.** The rank-$d/2$ Haar-measure encryption of classical bits (i.e. 2 messages) achieves strong untelegraphable-indistinguishable security, with telegraphing-distinguishing value upper bounded as
--   $$c^2_{1\to1}(\mathcal Q|\mathcal M)\le\frac12+\frac1{2\sqrt{d+1}} .$$
--   Precisely: (i) for every even $d\ge2$, $c^2_{1\to1}(\mathcal Q_{d/2,2}|\mathcal M)\le\frac12+\frac1{2\sqrt{d+1}}$, the supremum over all telegraphing-distinguishing attacks (measurement channels of any finite output dimension, POVMs measurable in the key $U\in U(d)$); (ii) along $d=2^\lambda$ ($\lambda\ge1$) there is a negligible function $\eta$ with $c^2_{1\to1}(\mathcal Q_{2^{\lambda-1},2}|\mathcal M)\le\frac12+\eta(\lambda)$ for every $\lambda\ge1$.
--
--   Differences from the source:
--   - reading: "achieves strong untelegraphable-indistinguishable security" (Definition 4 defines "strong" only for efficient families $\{\mathcal Q_\lambda\}$) → there is a negligible $\eta$ with value $\le\frac12+\eta(\lambda)$ for every $\lambda$, along $d=2^\lambda$ ($\lambda\ge1$); reason: the Haar scheme is not efficient (Remark 1); this is the security-parameter family the bound is about, and it is implied by the explicit bound
--   - encoding: dimension $d$ of the rank-$d/2$ scheme → even $d\ge2$; reason: rank $d/2$ must be a positive integer
--   - reading: ℳ, "the set of all measurement channels" (not defined further) → channels $\Phi(\rho)=\sum_x\operatorname{Tr}[P_x\rho]\,|x\rangle\langle x|$ for a POVM $\{P_x\}$ indexed by a product orthonormal basis $|x\rangle=W_0|x_0\rangle\otimes\cdots\otimes W_{s-1}|x_{s-1}\rangle$ of the receivers' space; reason: the form used in the converse of Lemma 1 (p. 11); a product basis so that every receiver holds a classical outcome
--   - reading: key-dependent POVMs $P^{i,k}_m$ integrated over $k$ with no measurability stated → each entry of $k\mapsto P^{i,k}_m$ ($m\in M_0$) is measurable, and each ciphertext entry $k\mapsto\sigma^k_m$ is measurable; reason: needed for the cloning probability (an integral over keys) to be defined; every attack of the paper satisfies it
--   - encoding: receivers' spaces $B_i$ of arbitrary finite dimension; supremum over all attacks → $B_i=\mathbb C^{b_i}$, supremum over all dimension vectors $b$ and all attacks; operators are matrices indexed by finite types, $H^{\otimes t}$ indexed by $\mathrm{Fin}\,t\to\iota$; reason: every finite-dimensional space is isomorphic to some $\mathbb C^{b}$; no instance changes
-- source:
--   Broadbent, Culf, Rochette, Optimal Untelegraphable Encryption and Implications for Uncloneable Encryption, arXiv:2510.00903v1, Theorem 2, p. 13

import Mathlib
import Definitions.hex_11.hex_1a.Def_UntelegraphableEnc_HaarScheme

open Matrix MeasureTheory
open scoped ComplexOrder

namespace UntelegraphableEnc

/-- **Theorem 2** (arXiv:2510.00903v1, Theorem 2, p. 13). The rank-`d/2` Haar-measure encryption
of classical bits (i.e. `2` messages) achieves strong untelegraphable-indistinguishable security,
with telegraphing-distinguishing value upper bounded as `c²_{1→1}(Q|ℳ) ≤ 1/2 + 1/(2√(d+1))`.

First conjunct: for every even `d ≥ 2`, `c²_{1→1}(Q_{d/2,2}|ℳ) ≤ 1/2 + 1/(2√(d+1))` (key Haar on
`U(d)`). Second conjunct ("strong" security, reading of Definition 4): along `d = 2^λ` (`λ ≥ 1`)
the scheme is `η(λ)`-untelegraphable-indistinguishable secure for a negligible `η`. -/
theorem theorem_2 :
    (∀ d : ℕ, 2 ≤ d → Even d →
      cloningValue (haarQECM (d / 2) 2) 2 1 1 measChannels ≤
        1 / 2 + 1 / (2 * Real.sqrt ((d : ℝ) + 1))) ∧
    (∃ η : ℕ → ℝ, Negligible η ∧ ∀ l : ℕ, 1 ≤ l →
      cloningValue (haarQECM (2 ^ l / 2) 2) 2 1 1 measChannels ≤ 1 / 2 + η l) := by sorry

end UntelegraphableEnc
