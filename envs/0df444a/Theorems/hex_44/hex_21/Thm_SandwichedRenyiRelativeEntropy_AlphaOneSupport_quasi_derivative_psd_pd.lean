-- Prove2me | Theorems.hex_44.hex_21.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_quasi_derivative_psd_pd
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.quasi_derivative_psd_pd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:51.409921+00:00
-- url     : https://prove2.me/theorems/44216e20-944a-556a-8941-30afeb1783f2
-- title:
--   Alpha One Support: quasi derivative psd pd
-- statement:
--   The quasi-entropy derivative with a possibly singular PSD first input.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportContinuity.lean#L71-L77
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportContinuity.lean#L71-L77

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.quasi_derivative_psd_pd {ρ σ : L H} (hρ : 0 ≤ ρ)
    (hσ : σ ∈ pdSetLM) :
    HasDerivAt (fun α => (sandwichedQuasi α ρ σ).re)
      (Tr (ρ * (CFC.log ρ - CFC.log σ))).re 1 := by sorry
