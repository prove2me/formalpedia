-- Prove2me | Theorems.hex_2f.hex_91.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_hasDerivAt_trace_rpow_of_nonneg
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.hasDerivAt_trace_rpow_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:16.470926+00:00
-- url     : https://prove2.me/theorems/2f91151a-9ae1-58b6-8971-765fc228c8c0
-- title:
--   Alpha One Support: has Deriv At trace rpow of nonneg
-- statement:
--   The fixed-base trace-power derivative for a possibly singular PSD operator.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L55-L87
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L55-L87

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

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.hasDerivAt_trace_rpow_of_nonneg {K : B H} (hK : 0 ≤ K) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => (Tr ((CFC.rpow K t : B H) : L H)).re)
      (Tr ((CFC.rpow K s * CFC.log K : B H) : L H)).re s := by sorry
