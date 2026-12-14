-- Prove2me | Theorems.hex_1a.hex_e5.Thm_NoisyStorageOT_uncertainty_product
-- name    : NoisyStorageOT.uncertainty_product
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:52.095999+00:00
-- url     : https://prove2.me/theorems/1ae52e13-d940-53f9-9d8b-9133aa574fef
-- title:
--   Sec. II.A: $\prod_iP_g(X_i|S_i(\sigma_{\bar C'}))\le\prod_i\Delta(S_i)\le\Delta_{\max}^n$
-- statement:
--   Let $n\ge1$ and let $S_i:\mathbb C^2\to\mathbb C^{d_i}$ ($i=1,\dots,n$) be quantum channels, with $C'$ the choice bit of p. 4 and $\bar C'$ the other basis. Then
--   $$\prod_iP_g(X_i|S_i(\sigma_{\bar C'}))\le\prod_i\Delta(S_i)\le(\Delta_{\max})^n,\qquad\Delta_{\max}=\max_i\Delta(S_i).$$
--
--   Differences from the source:
--   - reading: $\Delta$ is introduced only through the inequality (4) → $\Delta(S)=\sqrt{P_g(X|S(\sigma_+))P_g(X|S(\sigma_\times))}$, the tight value; reason: the paper's maximization of $\Delta$ (Theorem 2), Lemma 3 and the values on pp. 3, 5 and 7 are about the tight value
--   - encoding: super-operators $S_i:\mathbb C^2\to\mathbb C^{k}$ → Kraus-form channels `WildeQIT.QChannel (Fin 2) (Fin k)`; reason: Choi-Kraus theorem: the same set of maps
--   - encoding: $n$ qubits, $\Delta_{\max}=\max_i\Delta(S_i)$ → $1\le n$; reason: $\max_i\Delta(S_i)$ over an empty index set is undefined; only $n=0$ is excluded
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. II.A, uncertainty bound for C̄′ (p. 4)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_d4.hex_9f.Def_NoisyStorageOT_Protocol1

/-!
# NoisyStorageOT.uncertainty_product

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Sec. II.A, uncertainty bound for `C̄′` (p. 4).

"Due to the uncertainty relation for each `S_i` (from Eq. (4)) it then holds that
`∏_i P_g(X_i|S_i(σ_{C̄′})) ≤ ∏_i Δ(S_i) ≤ (Δ_max)^n` where `Δ_max := max_i Δ(S_i)`."
(The overline on `C′` is lost in the text layer; checked on the page image.)
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem uncertainty_product {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (S : (i : Fin n) → WildeQIT.QChannel (Fin 2) (Fin (d i))) :
    ∏ i, PgBasis (S i).apply (choiceC' S).other ≤ ∏ i, Delta (S i) ∧
      ∏ i, Delta (S i) ≤ DeltaMax S ^ n := by sorry

end NoisyStorageOT
