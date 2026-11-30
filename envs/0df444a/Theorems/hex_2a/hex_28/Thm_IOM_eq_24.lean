-- Prove2me | Theorems.hex_2a.hex_28.Thm_IOM_eq_24
-- name    : IOM.eq_24
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:19:55.320886+00:00
-- url     : https://prove2.me/theorems/2a281f96-5e58-4f23-9dbd-f71dc3f0da27
-- title:
--   Appendix D, eq. (24) — the random-function advantage is at most Pr[bad]
-- statement:
--   Let $64 \le \tau \le 128$, and let $\mathcal{A}$ be a privacy adversary that on every path makes at most $q$ queries, with total plaintext length at most $\sigma$ blocks and every nonce at most $\ell_N$ blocks long, never repeats a nonce, and keeps every query in GCM's domain. Then
--   $$\mathbf{Adv}^{\mathrm{priv}}_{\mathrm{GCM}[\mathrm{Rand}(n), \tau]}(\mathcal{A}) \le \Pr[\mathcal{A}^{G_0} \text{ sets } \mathsf{bad}],$$
--   where Game $G_0$ (Fig. 6, without the boxed statements) draws $L$ uniformly and records $F(0^n) \leftarrow L$; on each query $(N_i, A_i, M_i)$ it computes the counters $I_i[0], \ldots, I_i[m_i]$ as GCM does, draws a fresh uniform block $S_i[j]$ for each, sets $\mathsf{bad}$ if $I_i[j]$ is already a recorded point of $F$, records $F(I_i[j]) \leftarrow S_i[j]$, and returns $C_i = M_i \oplus \mathsf{msb}_{|M_i|}(S_i[1], \ldots, S_i[m_i])$ and $T_i = \mathsf{msb}_\tau(S_i[0] \oplus \mathsf{GHASH}_L(A_i, C_i))$. $\Pr[\mathcal{A}^{G_0} \text{ sets } \mathsf{bad}]$ is the probability that the flag is set at the end of $\mathcal{A}$'s run.
--
--   **Formalization note.** The statement compares the GCM oracle with a random function directly against Game $G_0$; Game $G_1$, the lazy-sampling simulation of the GCM oracle, is not defined in the bundle and belongs to the proof.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 22, Appendix D, eq. (24)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem eq_24 (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : PrivAdv)
    (hA : PrivResources τ q σ ℓN A) :
    advPriv τ randFunc A ≤ prG0 τ A fun s => s.bad = true := by sorry

end IOM
