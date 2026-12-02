-- Prove2me | Theorems.hex_11.hex_8e.Thm_SandwichedRenyiRelativeEntropy_trace_re_pos_of_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.trace_re_pos_of_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:46.274176+00:00
-- url     : https://prove2.me/theorems/118eac36-5e14-540d-9423-32c1c66bc0ff
-- title:
--   Sandwiched Renyi Relative Entropy: trace re pos of pd Set LM
-- statement:
--   For any positive-definite operator in `pdSetLM`, the trace is a real positive number.
--       Proof: trace = sum of eigenvalues; each eigenvalue is ≥ 0 (from positivity) and ≠ 0
--       (from invertibility), hence > 0. The sum over a nonempty index set of positives is positive.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/TracePositiveDefinite.lean#L45-L81
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/TracePositiveDefinite.lean#L45-L81

import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.trace_re_pos_of_pdSetLM {A : L ℋ} (hA : A ∈ pdSetLM (ℋ := ℋ)) :
    0 < (Tr A).re := by sorry
