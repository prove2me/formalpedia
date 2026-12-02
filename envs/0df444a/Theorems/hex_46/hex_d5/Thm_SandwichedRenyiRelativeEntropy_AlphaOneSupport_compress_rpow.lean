-- Prove2me | Theorems.hex_46.hex_d5.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compress_rpow
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:32.493678+00:00
-- url     : https://prove2.me/theorems/46d5d4c7-bc82-55d1-8a5d-b74db87e69ab
-- title:
--   Alpha One Support: compress rpow
-- statement:
--   Compression intertwines every real power, including the identity at zero.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L141-L148
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L141-L148

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_rpow {A σ : L H} [Nontrivial (supportSpace σ)]
    (hA : 0 ≤ A) (hsupp : SupportLE A σ) (t : ℝ) :
    compress σ (CFC.rpow A t) = CFC.rpow (compress σ A) t := by sorry
