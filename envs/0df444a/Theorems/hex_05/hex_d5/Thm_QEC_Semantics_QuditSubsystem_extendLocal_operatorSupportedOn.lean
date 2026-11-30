-- Prove2me | Theorems.hex_05.hex_d5.Thm_QEC_Semantics_QuditSubsystem_extendLocal_operatorSupportedOn
-- name    : QEC.Semantics.QuditSubsystem.extendLocal_operatorSupportedOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T11:45:53.76329+00:00
-- url     : https://prove2.me/theorems/05d52e3a-19f4-42c3-b9d8-0c64985971cc
-- title:
--   Qudit Subsystem: extend Local operator Supported On
-- statement:
--   Every explicitly extended selected operator is selected-supported.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/ErrorCorrection/QuditSubsystem.lean#L386-L388
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/ErrorCorrection/QuditSubsystem.lean#L386-L388

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Semantics.QuditSubsystem
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {q : ι → Nat}

theorem QEC.Semantics.QuditSubsystem.extendLocal_operatorSupportedOn (S : QuditSubsystem q) (A : Operator S.selectedSystem) :
    S.OperatorSupportedOn (S.extendLocal A) := by sorry
