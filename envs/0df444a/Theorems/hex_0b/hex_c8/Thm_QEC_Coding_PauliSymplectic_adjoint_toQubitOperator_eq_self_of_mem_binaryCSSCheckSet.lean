-- Prove2me | Theorems.hex_0b.hex_c8.Thm_QEC_Coding_PauliSymplectic_adjoint_toQubitOperator_eq_self_of_mem_binaryCSSCheckSet
-- name    : QEC.Coding.PauliSymplectic.adjoint_toQubitOperator_eq_self_of_mem_binaryCSSCheckSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:23:29.582984+00:00
-- url     : https://prove2.me/theorems/0bc81ed7-22f3-4fc2-9125-260923c14646
-- title:
--   Pauli Symplectic: adjoint to Qubit Operator eq self of mem binary CSSCheck Set
-- statement:
--   CSS checks are interpreted as self-adjoint qubit-register operators.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L2136-L2143
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L2136-L2143

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]

theorem QEC.Coding.PauliSymplectic.adjoint_toQubitOperator_eq_self_of_mem_binaryCSSCheckSet
    (xCode zCode : LinearCode (ZMod 2) ι) {S : Binary ι}
    (hS : S ∈ binaryCSSCheckSet xCode zCode) :
    LinearMap.adjoint (toQubitOperator S) = toQubitOperator S := by sorry
