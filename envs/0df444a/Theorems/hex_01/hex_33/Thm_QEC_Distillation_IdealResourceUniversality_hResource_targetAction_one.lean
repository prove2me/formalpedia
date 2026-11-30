-- Prove2me | Theorems.hex_01.hex_33.Thm_QEC_Distillation_IdealResourceUniversality_hResource_targetAction_one
-- name    : QEC.Distillation.IdealResourceUniversality.hResource_targetAction_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T15:12:09.442573+00:00
-- url     : https://prove2.me/theorems/01339872-b3da-4160-b3bf-2a4ea8822cd0
-- title:
--   Ideal Resource Universality: h Resource target Action one
-- statement:
--   Residue one of the order-eight retry cycle is exactly the `-pi/4` phase.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Universality/IdealResourceUniversality.lean#L95-L102
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Universality/IdealResourceUniversality.lean#L95-L102

import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_18.hex_94.Def_QEC_Distillation_Universality_HAngleUniversality
import Definitions.hex_19.hex_53.Def_QEC_Distillation_Universality_HResourcePhase
import Definitions.hex_c2.hex_c2.Def_QEC_Distillation_Injection_PhaseInjection
import Definitions.hex_c4.hex_c0.Def_QEC_Distillation_Universality_TPhaseGeneratedUniversality
import Definitions.hex_72.hex_db.Def_QEC_Distillation_Universality_TResourcePhase
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.IdealResourceUniversality
open QEC.Semantics
open QEC.Semantics.Qubit
open GeneratedUniversality
open OneQubitMagic
open PhaseInjection
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators

theorem QEC.Distillation.IdealResourceUniversality.hResource_targetAction_one :
    phaseCycleTargetAction 8 (1 : ZMod 8) =
      phaseShiftOperator (-Real.pi / 4) := by sorry
