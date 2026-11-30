-- Prove2me | Theorems.hex_2c.hex_95.Thm_QEC_Distillation_tRejectedDataRaw_discardsFullPair
-- name    : QEC.Distillation.tRejectedDataRaw_discardsFullPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T21:31:10.236055+00:00
-- url     : https://prove2.me/theorems/2c95866e-1d4a-44c2-b6b1-2fcda0c539ff
-- title:
--   Distillation: t Rejected Data Raw discards Full Pair
-- statement:
--   The rejected source-T branch is discarded as a complete two-qubit right
--   factor.  This local trace-pairing proof rules out a one-qubit or normalized
--   postselection surrogate.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L1002-L1029
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L1002-L1029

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

theorem QEC.Distillation.tRejectedDataRaw_discardsFullPair (data : Operator QubitSpace)
    (t : DensityOperator QubitSpace) :
    tRejectedDataRaw data t =
      (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false)) • data := by sorry
