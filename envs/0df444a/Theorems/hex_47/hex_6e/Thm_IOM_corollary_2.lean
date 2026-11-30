-- Prove2me | Theorems.hex_47.hex_6e.Thm_IOM_corollary_2
-- name    : IOM.corollary_2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:08:36.97687+00:00
-- url     : https://prove2.me/theorems/476ec963-a7a4-4e3d-be78-bea026fb441e
-- title:
--   Corollary 2 — the counter-collision bound β(r_max)(ℓ_N + 1)/2^n
-- statement:
--   Let $0 \le r \le r_{\max}$, let $N_1 \ne N_2$ be nonces in GCM's domain ($1 \le |N_i| \le 2^{64} - 1$) with $|N_1|, |N_2| \ne 96$, and let $\ell_N$ be a natural number with $|N_1|_{128}, |N_2|_{128} \le \ell_N$. Then
--   $$\Pr_L[\mathsf{Coll}_L(r, N_1, N_2)] \le \beta(r_{\max})(\ell_N + 1)/2^{128},$$
--   where $\beta(r_{\max}) = \max\{\alpha_{r'} \mid 0 \le r' \le r_{\max}\}$, $\alpha_{r'}$ is the number of distinct strings $\mathsf{str}_{32}(\mathsf{int}(Y) + r' \bmod 2^{32}) \oplus Y$ with $Y \in \{0,1\}^{32}$, $\mathsf{Coll}_L(r, N_1, N_2)$ is the event $\mathsf{inc}^r(\mathsf{GHASH}_L(\varepsilon, N_1)) \oplus \mathsf{GHASH}_L(\varepsilon, N_2) = 0^{128}$, and $\Pr_L$ is over $L$ uniform on 128-bit blocks.
--
--   **Formalization note.** $\beta(r_{\max})$ is taken to be the maximum of $\alpha_r$ over $0 \le r \le r_{\max}$, the least of the paper's admissible upper bounds; with $\beta(0) = \alpha_0 = 1$ as the paper defines it. The statement allows any $r_{\max}$, including $r_{\max} \ge 2^{32}$. The hypothesis $|N_i| \le 2^{64} - 1$ is GCM's domain for nonces (p. 3), which the corollary leaves implicit, as Lemma 2 does.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 10, Corollary 2

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem corollary_2 (rmax r : ℕ) (hr : r ≤ rmax) (N₁ N₂ : Bits) (ℓN : ℕ)
    (hne : N₁ ≠ N₂) (hN₁ : ValidNonce N₁) (hN₂ : ValidNonce N₂) (h₁ : N₁.length ≠ 96)
    (h₂ : N₂.length ≠ 96) (hℓ₁ : blockLen 128 N₁ ≤ ℓN) (hℓ₂ : blockLen 128 N₂ ≤ ℓN) :
    probL (fun L => Coll L r N₁ N₂) ≤ beta rmax * (ℓN + 1) / 2 ^ 128 := by sorry

end IOM
