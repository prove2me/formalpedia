-- Prove2me | Theorems.hex_3e.hex_aa.Thm_IOM_corollary_4
-- name    : IOM.corollary_4
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:57:46.705525+00:00
-- url     : https://prove2.me/theorems/3eaa0823-37cb-4bbc-b7bf-d8b90bbbdc66
-- title:
--   Corollary 4 — the authenticity bound with 96-bit nonces
-- statement:
--   Let $64 \le \tau \le 128$, and let $\mathcal{A}$ be an authenticity adversary satisfying the hypotheses of the Theorem 2 milestone with parameters $q$, $q'$, $\sigma$, $\ell_N$, $\ell_A$, and suppose moreover that on every such run every nonce it uses, in encryption and decryption queries alike, is exactly 96 bits long. Then, with $P$ a uniformly random permutation of 128-bit blocks, the probability that $\mathcal{A}$ forges is at most
--   $$\frac{0.5(\sigma + q + q' + 1)^2}{2^{128}} + \frac{q'(\ell_A + 1)}{2^\tau}.$$
--
--   **Formalization note.** "Then" carries over Theorem 2's hypotheses on $\mathcal{A}$, as the bound uses $q$, $q'$, $\sigma$ and $\ell_A$. "The nonce length is restricted to 96 bits" is read as applying to decryption queries too.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 12, Corollary 4

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem corollary_4 (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv)
    (hA : AuthResources τ q q' σ ℓN ℓA A) (h96 : AuthNonces96 τ A) :
    advAuth τ randPerm A ≤ 0.5 * (σ + q + q' + 1) ^ 2 / 2 ^ 128 + q' * (ℓA + 1) / 2 ^ τ := by sorry

end IOM
