-- Prove2me | Theorems.hex_17.hex_4c.Thm_IOM_eq_23
-- name    : IOM.eq_23
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:13:37.199257+00:00
-- url     : https://prove2.me/theorems/174ce64e-b1a9-5eeb-a3f6-d6869e4d1016
-- title:
--   Appendix D, eq. (23) — from a random permutation to a random function
-- statement:
--   Let $64 \le \tau \le 128$, and let $\mathcal{A}$ be a privacy adversary (an interaction tree, every path of which is finite, that queries $(N, A, M)$, draws random numbers and outputs a bit) that on every path makes at most $q$ queries, with total plaintext length at most $\sigma$ blocks and every nonce at most $\ell_N$ blocks long, never repeats a nonce, and keeps every query in GCM's domain ($1 \le |N| \le 2^{64} - 1$, $|A| \le 2^{64} - 1$, $|M| \le 128(2^{32} - 2)$). Then
--   $$\mathbf{Adv}^{\mathrm{priv}}_{\mathrm{GCM}[\mathrm{Perm}(n), \tau]}(\mathcal{A}) \le \mathbf{Adv}^{\mathrm{priv}}_{\mathrm{GCM}[\mathrm{Rand}(n), \tau]}(\mathcal{A}) + \frac{(\sigma + q + 1)^2}{2^{129}},$$
--   where $\mathbf{Adv}^{\mathrm{priv}}_{\mathrm{GCM}[K, \tau]}(\mathcal{A}) = \Pr[\mathcal{A}^{\mathrm{GCM}\text{-}\mathcal{E}_E} \Rightarrow 1] - \Pr[\mathcal{A}^{\text{\textdollar}} \Rightarrow 1]$, with $E$ a uniformly random permutation of 128-bit blocks for $\mathrm{Perm}(n)$ and a uniformly random function for $\mathrm{Rand}(n)$, and $\text{\textdollar}$ the oracle returning $|M| + \tau$ uniformly random bits.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 22, Appendix D, eq. (23)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem eq_23 (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : PrivAdv)
    (hA : PrivResources τ q σ ℓN A) :
    advPriv τ randPerm A ≤ advPriv τ randFunc A + (σ + q + 1) ^ 2 / 2 ^ 129 := by sorry

end IOM
