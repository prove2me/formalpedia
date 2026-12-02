-- Prove2me | Theorems.hex_20.hex_14.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compress_nonneg
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:48:02.665154+00:00
-- url     : https://prove2.me/theorems/2014f58e-b793-5995-a216-e1931bac2898
-- title:
--   Alpha One Support: compress nonneg
-- statement:
--   Orthogonal compression preserves nonnegativity, also on a trivial corner.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L224-L237
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupport.lean#L224-L237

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
omit [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.compress_nonneg {ρ σ : L H} (hρ : 0 ≤ ρ) : 0 ≤ compress σ ρ := by sorry
