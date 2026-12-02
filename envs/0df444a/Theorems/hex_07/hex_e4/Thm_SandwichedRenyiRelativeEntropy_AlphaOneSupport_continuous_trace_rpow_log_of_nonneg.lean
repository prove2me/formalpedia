-- Prove2me | Theorems.hex_07.hex_e4.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_continuous_trace_rpow_log_of_nonneg
-- name    : SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuous_trace_rpow_log_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:50:13.641452+00:00
-- url     : https://prove2.me/theorems/07e4e7d8-575a-50f2-8789-39e70fd42686
-- title:
--   Alpha One Support: continuous trace rpow log of nonneg
-- statement:
--   For a fixed PSD matrix the weighted log trace is continuous in all exponents.
--   Zero eigenvalues contribute zero even at exponent zero, because log 0 = 0.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L207-L240
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneSupportResiduals.lean#L207-L240

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]

theorem SandwichedRenyiRelativeEntropy.AlphaOneSupport.continuous_trace_rpow_log_of_nonneg {K : B H} (hK : 0 ≤ K) :
    Continuous (fun s : ℝ => (Tr ((CFC.rpow K s * CFC.log K : B H) : L H)).re) := by sorry
