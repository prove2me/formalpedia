-- Prove2me | Theorems.hex_2a.hex_f8.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_continuous_weightedScalar
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuous_weightedScalar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:24.956883+00:00
-- url     : https://prove2.me/theorems/2af824c1-4c55-5306-b551-7a0b534a4f50
-- title:
--   Alpha One Support: continuous weighted Scalar
-- statement:
--   The Alpha One Support construction uses the continuous weighted Scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L172-L177
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L172-L177

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuous_weightedScalar {s : ℝ} (hs : 0 < s) :
    Continuous (weightedScalar s) := by sorry
