-- Prove2me | Theorems.hex_07.hex_00.Thm_EntPurification_lemma_2
-- name    : EntPurification.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:48.632063+00:00
-- url     : https://prove2.me/theorems/070058a9-d775-52b8-ac98-0fa2661e1377
-- title:
--   Lemma 2 (Monotonicity of the Entanglement of Purification): Eqs. (16), (17), (18)
-- statement:
--   Let $\rho$ be a bipartite density matrix.
--   (16) For every TCP map $S_A$ of Alice, $E_p((S_A\otimes1)(\rho))\le E_p(\rho)$.
--   (17) If Alice measures with operators $\{A_i\}$, $\sum_iA_i^\dagger A_i=1$, obtaining $\rho_i=(A_i\otimes1)\rho(A_i\otimes1)^\dagger/p_i$ with probability $p_i=\mathrm{Tr}((A_i\otimes1)\rho(A_i\otimes1)^\dagger)$, then $\sum_{i:\,p_i\ne0}p_iE_p(\rho_i)\le E_p(\rho)$.
--   (18) For every local operation $L$ assisted by $m$ qubits of communication (to any output systems), $E_p(L(\rho))\le E_p(\rho)+m$.
--
--   Differences from the source:
--   - reading: "Alice carries out a local measurement on ρ through which she obtains the state ρᵢ with probability pᵢ" → measurement operators Aᵢ : H_A → H_A″ (any finite outcome set and output), Σ Aᵢ†Aᵢ = 1, ρᵢ = (Aᵢ ⊗ 1)ρ(Aᵢ ⊗ 1)†/pᵢ, sum over pᵢ ≠ 0; reason: the proof (p. 5) uses exactly |ψᵢ⟩ ∝ (Aᵢ ⊗ I)|ψ⟩; outcomes of probability 0 produce no state
--   - reading: local operations (TCP maps on one party, ancillas allowed) assisted by m qubits of classical or quantum communication (pp. 1, 4, 7) → IsLOq m L: L is a finite composition of local Kraus-form channels of Alice or of Bob (any finite output) and transmissions of q-qubit registers in either direction, of total cost Σ q ≤ m; reason: the paper gives no formal protocol model; classical messages are sent as qubits ("we may as well call all communication quantum communication", p. 1); measurements with classical registers are TCP maps
--   - encoding: Ep(ρ) = min over purifications ψ ∈ H_{AA′} ⊗ H_{BB′} of E(ψ) (Eq. (4)) → Ep ρ = sInf over all a, b : ℕ and unit vectors ψ on (A × Fin a) × (B × Fin b) with Tr_{A′B′}|ψ⟩⟨ψ| = ρ of S(Tr_{AA′}|ψ⟩⟨ψ|); reason: every finite purifying system is Fin a up to relabelling, which does not change the entropy; attainment of the minimum is the separate Lemma 1; the set is nonempty for a density matrix and bounded below by 0
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
-- source:
--   arXiv:quant-ph/0202044v3, Lemma 2, p. 4

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Lemma 2, p. 4.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Lemma 2 (Monotonicity of the Entanglement of Purification)** (p. 4). For every bipartite
density matrix `ρ`:
(16) `Ep((S_A ⊗ 1)(ρ)) ≤ Ep(ρ)` for every TCP map `S_A` of Alice;
(17) if Alice measures with operators `{Aᵢ}` (`∑ᵢ Aᵢ† Aᵢ = 1`), obtaining
`ρᵢ = (Aᵢ ⊗ 1) ρ (Aᵢ ⊗ 1)† / pᵢ` with probability `pᵢ = Tr((Aᵢ ⊗ 1) ρ (Aᵢ ⊗ 1)†)`, then
`∑_{pᵢ ≠ 0} pᵢ Ep(ρᵢ) ≤ Ep(ρ)`;
(18) `Ep(L(ρ)) ≤ Ep(ρ) + m` for every local operation `L` assisted by `m` qubits of
communication. -/
theorem lemma_2 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityOperator ρ) :
    (∀ {A'' : Type} [Fintype A''] [DecidableEq A''] (SA : QChannel A A''),
      Ep (chanA SA ρ) ≤ Ep ρ) ∧
    (∀ {I A'' : Type} [Fintype I] [Fintype A''] [DecidableEq A''] (K : I → Matrix A'' A ℂ),
      ∑ i, (K i)ᴴ * K i = 1 →
      ∑ i ∈ Finset.univ.filter
          (fun i => ((K i ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (K i ⊗ₖ (1 : Matrix B B ℂ))ᴴ).trace.re ≠ 0),
        ((K i ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (K i ⊗ₖ (1 : Matrix B B ℂ))ᴴ).trace.re *
          Ep ((((K i ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (K i ⊗ₖ (1 : Matrix B B ℂ))ᴴ).trace.re⁻¹ : ℂ) •
            ((K i ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (K i ⊗ₖ (1 : Matrix B B ℂ))ᴴ)) ≤ Ep ρ) ∧
    (∀ (m : ℕ) {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
      (L : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ),
      IsLOq m L → Ep (L ρ) ≤ Ep ρ + m) := by sorry

end EntPurification
