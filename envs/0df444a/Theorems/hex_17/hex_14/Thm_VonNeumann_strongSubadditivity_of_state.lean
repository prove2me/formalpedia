-- Prove2me | Theorems.hex_17.hex_14.Thm_VonNeumann_strongSubadditivity_of_state
-- name    : VonNeumann.strongSubadditivity_of_state
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:32.527398+00:00
-- url     : https://prove2.me/theorems/1714590f-54c4-550f-8c18-b6d07f22ac45
-- title:
--   Von Neumann: strong Subadditivity of state
-- statement:
--   **Strong subadditivity for an arbitrary finite-dimensional state**:
--
--   S(ρ_ABC) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC).
--
--   The state assumptions are only that the tripartite density operator is
--   positive semidefinite and has trace one; no additional faithfulness is assumed.
--   The proof mixes ρ with the maximally mixed product state, applies the provider
--   `strongSubadditivity` at every positive mixing parameter, and closes the
--   inequality at zero using `tendsto_vonNeumannEntropy_faithful_mix`.
--
--   Original statement: Lieb–Ruskai (1973); Carlen (2025), Theorem 7.58, Eq. (7.5.1).
--   The existing proof uses Umegaki DPI and faithful mixing.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L379-L491
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L379-L491

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋA ℋB ℋC : Type u} [Qudit ℋA] [Qudit ℋB] [Qudit ℋC]
variable [Nontrivial ℋA] [Nontrivial ℋB] [Nontrivial ℋC]

theorem VonNeumann.strongSubadditivity_of_state
    (ρ : L (ℋA ⊗[ℂ] (ℋB ⊗[ℂ] ℋC)))
    (hρ : 0 ≤ ρ)
    (hTr : Tr ρ = 1) :
    vonNeumannEntropy ρ +
        vonNeumannEntropy
          (QuantumChannel.traceOutRight (QuantumChannel.traceOutLeft ρ)) ≤
      vonNeumannEntropy (QuantumChannel.traceOutThird ρ) +
        vonNeumannEntropy (QuantumChannel.traceOutLeft ρ) := by sorry
