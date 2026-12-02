-- Prove2me | Theorems.hex_3b.hex_2f.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_aeval_apply_eigenvector_lm
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.aeval_apply_eigenvector_lm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:52:17.886004+00:00
-- url     : https://prove2.me/theorems/3b2fff11-a87c-533c-852f-43cb4b14b62e
-- title:
--   Alpha One Support: aeval apply eigenvector lm
-- statement:
--   Polynomial functional calculus on an eigenvector, entirely in linear maps.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L33-L54
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportCompression.lean#L33-L54

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
omit [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.aeval_apply_eigenvector_lm (A : L H) (μ : ℂ) (v : H)
    (hv : A v = μ • v) (q : Polynomial ℝ) :
    Polynomial.aeval A q v = Polynomial.aeval μ q • v := by sorry
