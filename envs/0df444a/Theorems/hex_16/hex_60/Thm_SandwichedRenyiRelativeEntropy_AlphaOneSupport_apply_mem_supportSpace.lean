-- Prove2me | Theorems.hex_16.hex_60.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_apply_mem_supportSpace
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.apply_mem_supportSpace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:01.942961+00:00
-- url     : https://prove2.me/theorems/166059d3-c691-512b-b18f-e3eae0f2a12f
-- title:
--   Alpha One Support: apply mem support Space
-- statement:
--   The image of a self-adjoint input with support inclusion lies in the sigma support.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L193-L198
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L193-L198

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
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.apply_mem_supportSpace {ρ σ : L H} (hρ : 0 ≤ ρ) (hsupp : SupportLE ρ σ)
    (x : H) : ρ x ∈ supportSpace σ := by sorry
