-- Prove2me | Theorems.hex_20.hex_41.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_log_compress_apply
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_log_compress_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:38.090178+00:00
-- url     : https://prove2.me/theorems/2041a719-034d-5b56-91d1-3e2be99b532e
-- title:
--   Alpha One Support: coe log compress apply
-- statement:
--   Totalized logarithms reduce to the same interpolating polynomial on the support.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L135-L138
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L135-L138

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_log_compress_apply {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) (x : supportSpace σ) :
    (CFC.log (compress σ A) x : H) = CFC.log A (x : H) := by sorry
