-- Prove2me | Theorems.hex_3b.hex_53.Thm_EntPurification_lemma_3
-- name    : EntPurification.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:02.496395+00:00
-- url     : https://prove2.me/theorems/3b537df1-6268-508a-adf7-5033f327b86d
-- title:
--   Lemma 3 (Monotonicity Properties of Mutual Information): Eqs. (32), (33)
-- statement:
--   Let $L$ be a series of local operations assisted by $m$ qubits of two-way communication. Then (32) $I_q(L(\sigma))\le I_q(\sigma)+2m$ for all states $\sigma$, and (33) $I_c(L(|\psi\rangle\langle\psi|))\le I_c(|\psi\rangle\langle\psi|)+m$ for all pure states $|\psi\rangle$.
--
--   Differences from the source:
--   - reading: local operations (TCP maps on one party, ancillas allowed) assisted by m qubits of classical or quantum communication (pp. 1, 4, 7) → IsLOq m L: L is a finite composition of local Kraus-form channels of Alice or of Bob (any finite output) and transmissions of q-qubit registers in either direction, of total cost Σ q ≤ m; reason: the paper gives no formal protocol model; classical messages are sent as qubits ("we may as well call all communication quantum communication", p. 1); measurements with classical registers are TCP maps
--   - encoding: max over local measurements M_A, M_B (Eq. (21)) → Ic: sSup over POVMs with finite outcome sets Fin k, Fin l; reason: the set of values is nonempty and bounded above (by Iq); max vs sup is the attainment question, not used
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Lemma 3, p. 7

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Lemma 3, p. 7.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Lemma 3 (Monotonicity Properties of Mutual Information)** (p. 7). Let `L` be a series of
local operations assisted by `m` qubits of two-way communication. Then
(32) `Iq(L(σ)) ≤ Iq(σ) + 2m` for all states `σ`, and
(33) `Ic(L(|ψ⟩⟨ψ|)) ≤ Ic(|ψ⟩⟨ψ|) + m` for all pure states `|ψ⟩`. -/
theorem lemma_3 (m : ℕ) {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (L : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ) (hL : IsLOq m L) :
    (∀ σ : Matrix (A × B) (A × B) ℂ, IsDensityOperator σ → Iq (L σ) ≤ Iq σ + 2 * m) ∧
    (∀ ψ : A × B → ℂ, IsUnitVec ψ → Ic (L (proj ψ)) ≤ Ic (proj ψ) + m) := by sorry

end EntPurification
