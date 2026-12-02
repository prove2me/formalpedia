-- Prove2me | Theorems.hex_29.hex_8e.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_tendsto_of_log_derivative
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.tendsto_of_log_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:24.474429+00:00
-- url     : https://prove2.me/theorems/298ef8e6-d202-513e-933a-d5ca2db0ec80
-- title:
--   Alpha One Support: tendsto of log derivative
-- statement:
--   Turn the explicit log derivative into the two-sided punctured limit.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L149-L173
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L149-L173

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.tendsto_of_log_derivative {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ)
    (hd : HasDerivAt (fun α => Real.log (sandwichedQuasi α ρ σ).re)
      (umegakiNorm ρ σ) 1) :
    Filter.Tendsto (fun α => sandwichedRenyiDiv α ρ σ) (𝓝[≠] (1 : ℝ))
      (𝓝 (umegakiNorm ρ σ)) := by sorry
