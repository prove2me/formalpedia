-- Prove2me | Theorems.hex_47.hex_2f.Thm_LiebAndoTrace_liebTraceMap_rpow_eq_andoTraceMap_lm
-- name    : LiebAndoTrace.liebTraceMap_rpow_eq_andoTraceMap_lm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:10.206152+00:00
-- url     : https://prove2.me/theorems/472f2ff1-2ef1-5b97-bbcc-f016eb75128c
-- title:
--   Lieb Ando Trace: lieb Trace Map rpow eq ando Trace Map lm
-- statement:
--   Compose powers on positive LM inputs, including the β=0 endpoint.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsDirect.lean#L531-L554
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/LinearMapsDirect.lean#L531-L554

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_1b.hex_64.Def_Quantum_TraceInequality_LiebAndo_TraceMapLM
import Definitions.hex_c4.hex_75.Def_Quantum_TraceInequality_LiebAndo_LinearMapsDirect
set_option autoImplicit true
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean Module.End Polynomial
open LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
attribute [local instance] LiebAndoTrace.linearTraceNonnegSpectrumClass
variable [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem LiebAndoTrace.liebTraceMap_rpow_eq_andoTraceMap_lm {q r β : ℝ}
    (hβmul : β * (1 - q) = -r) (K A B : L ℋ)
    (hB : B ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ)) :
    liebTraceMap q K A (B ^ β) = andoTraceMap q r K A B := by sorry
