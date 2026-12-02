-- Prove2me | Theorems.hex_3f.hex_e2.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_log_apply_eq_zero_of_mem_ker
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.log_apply_eq_zero_of_mem_ker
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:02.677258+00:00
-- url     : https://prove2.me/theorems/3fe288a5-c6bc-58a2-9e32-eac74d1af5e2
-- title:
--   Alpha One Support: log apply eq zero of mem ker
-- statement:
--   Totalized log vanishes on the kernel; this explicitly uses Real.log 0 = 0.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L270-L282
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L270-L282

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

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.log_apply_eq_zero_of_mem_ker {A : L H} (hA : 0 ≤ A) {x : H}
    (hx : x ∈ LinearMap.ker A) : CFC.log A x = 0 := by sorry
