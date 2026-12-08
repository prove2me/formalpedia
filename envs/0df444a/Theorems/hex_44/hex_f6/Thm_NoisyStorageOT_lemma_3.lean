-- Prove2me | Theorems.hex_44.hex_f6.Thm_NoisyStorageOT_lemma_3
-- name    : NoisyStorageOT.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:04.354797+00:00
-- url     : https://prove2.me/theorems/44f66af0-5793-5ca1-b8f1-947b5824d490
-- title:
--   Lemma 3: a qubit channel with $P_g(X|S(\sigma_+))\cdot P_g(X|S(\sigma_\times))=1$ is reversible
-- statement:
--   Let $S:\mathbb C^2\to\mathbb C^k$ be a quantum channel. If $P_g(X|S(\sigma_+))\cdot P_g(X|S(\sigma_\times))=1$, then $S$ is reversible: there is a quantum channel $R:\mathbb C^k\to\mathbb C^2$ with $R(S(\rho))=\rho$ for every qubit operator $\rho$.
--
--   Differences from the source:
--   - encoding: super-operators $S_i:\mathbb C^2\to\mathbb C^{k}$ → Kraus-form channels `WildeQIT.QChannel (Fin 2) (Fin k)`; reason: Choi-Kraus theorem: the same set of maps
--   - reading: "are reversible operations" → there is a channel $R$ with $R\circ S=\mathrm{id}$; reason: the proof (p. 9) constructs such a recovery channel
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Lemma 3

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84

/-!
# NoisyStorageOT.lemma_3

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Lemma 3 (p. 3; restated and proved on p. 9).

"Lemma 3 The only superoperators `S : ℂ² → ℂ^k` for which
`P_g(X|S(σ_+)) · P_g(X|S(σ_×)) = 1`, (5) are reversible operations."

Reversible: there is a channel `R : ℂ^k → ℂ²` with `R ∘ S = id`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem lemma_3 {k : ℕ} (S : WildeQIT.QChannel (Fin 2) (Fin k))
    (h : PgBasis S.apply .plus * PgBasis S.apply .cross = 1) :
    ∃ R : WildeQIT.QChannel (Fin k) (Fin 2), ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ,
      R.apply (S.apply ρ) = ρ := by sorry

end NoisyStorageOT
