-- Prove2me | Theorems.hex_2f.hex_c4.Thm_VonNeumann_tendsto_vonNeumannEntropy_faithful_mix
-- name    : VonNeumann.tendsto_vonNeumannEntropy_faithful_mix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:21.507189+00:00
-- url     : https://prove2.me/theorems/2fc48c4a-252f-5736-993c-4f6b2a17daf2
-- title:
--   Von Neumann: tendsto von Neumann Entropy faithful mix
-- statement:
--   **Finite-dimensional entropy closure along a faithful mixture**:
--   for `ρ ≥ 0` and `c > 0`, the von Neumann entropy of
--   `(1 - λ)ρ + λ cI` converges to the entropy of `ρ` as `λ → 0⁺`.
--
--   This is the entropy-continuity input for removing faithful-marginal
--   hypotheses. It is a direct specialization of
--   `tendsto_tr_faithful_cross`, whose finite-dimensional eigenbasis proof
--   handles the singular `x log x` boundary by `x log x → 0` at zero.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L192-L202
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/SSA.lean#L192-L202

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
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem VonNeumann.tendsto_vonNeumannEntropy_faithful_mix {ρ : L ℋ}
    (hρ : 0 ≤ ρ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun lam : ℝ => vonNeumannEntropy
        (((1 - lam : ℝ) : ℂ) • ρ + ((lam * c : ℝ) : ℂ) • 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (vonNeumannEntropy ρ)) := by sorry
