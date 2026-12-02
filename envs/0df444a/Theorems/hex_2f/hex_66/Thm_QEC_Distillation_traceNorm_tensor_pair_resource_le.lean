-- Prove2me | Theorems.hex_2f.hex_66.Thm_QEC_Distillation_traceNorm_tensor_pair_resource_le
-- name    : QEC.Distillation.traceNorm_tensor_pair_resource_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T21:31:23.562496+00:00
-- url     : https://prove2.me/theorems/2f66ba60-55ce-427a-814b-616782b82f93
-- title:
--   Distillation: trace Norm tensor pair resource le
-- statement:
--   Replacing both members of a T-resource pair costs at most two copies of
--   the one-resource trace distance, by a two-term tensor telescope.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L1160-L1189
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L1160-L1189

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
open AdaptiveIdealClifford PhaseInjection

theorem QEC.Distillation.traceNorm_tensor_pair_resource_le
    (resource ideal : DensityOperator QubitSpace) :
    traceNorm
      (TensorProduct.map resource.toOperator resource.toOperator -
        TensorProduct.map ideal.toOperator ideal.toOperator) ≤
      2 * traceNorm (resource.toOperator - ideal.toOperator) := by sorry
