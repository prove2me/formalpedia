-- Prove2me | Theorems.hex_10.hex_52.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compress_sandwich
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_sandwich
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:34.376744+00:00
-- url     : https://prove2.me/theorems/10524f13-5bcc-5e9e-9aac-26cb18a96708
-- title:
--   Alpha One Support: compress sandwich
-- statement:
--   Compression intertwines the sandwich for all inner exponents.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L165-L179
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L165-L179

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_sandwich {ρ σ : L H} [Nontrivial (supportSpace σ)]
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) (t : ℝ) :
    compress σ (CFC.rpow σ t * ρ * CFC.rpow σ t) =
      CFC.rpow (compress σ σ) t * compress σ ρ * CFC.rpow (compress σ σ) t := by sorry
