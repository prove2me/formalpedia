-- Prove2me | Theorems.hex_45.hex_45.Thm_SandwichedRenyiRelativeEntropy_tendsto_sandwichedRenyiDiv_umegakiNorm_of_supportLE
-- name    : SandwichedRenyiRelativeEntropy.tendsto_sandwichedRenyiDiv_umegakiNorm_of_supportLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:56.477986+00:00
-- url     : https://prove2.me/theorems/4545e5db-244d-5d83-9377-5b3efd844421
-- title:
--   Sandwiched Renyi Relative Entropy: tendsto sandwiched Renyi Div umegaki Norm of support LE
-- statement:
--   The two-sided alpha-one limit on the full nonzero PSD support domain.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportLimit.lean#L48-L53
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportLimit.lean#L48-L53

import Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Definitions.hex_36.hex_00.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportLimit
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.tendsto_sandwichedRenyiDiv_umegakiNorm_of_supportLE {ρ σ : L H}
    (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0) (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    Filter.Tendsto (fun α => sandwichedRenyiDiv α ρ σ) (𝓝[≠] (1 : ℝ))
      (𝓝 (umegakiNorm ρ σ)) := by sorry
