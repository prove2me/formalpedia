-- Prove2me | Theorems.hex_3f.hex_63.Thm_QEC_Semantics_Qubit_localZSupport_adjoint
-- name    : QEC.Semantics.Qubit.localZSupport_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:21:26.676665+00:00
-- url     : https://prove2.me/theorems/3f63bb73-40c8-4559-a7bf-9c88d6af1ae1
-- title:
--   Qubit: local ZSupport adjoint
-- statement:
--   Support-level `Z` operators are self-adjoint.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L102-L119
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L102-L119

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
open QEC.Semantics
open QEC.Semantics.Qubit
open Classical
open scoped BigOperators
universe u
variable {ι : Type u}
variable [Fintype ι] [DecidableEq ι]

theorem QEC.Semantics.Qubit.localZSupport_adjoint (s : Finset ι) :
    LinearMap.adjoint (localZSupport s) = localZSupport s := by sorry
