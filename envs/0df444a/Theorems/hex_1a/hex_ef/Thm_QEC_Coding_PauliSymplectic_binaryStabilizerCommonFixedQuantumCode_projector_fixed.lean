-- Prove2me | Theorems.hex_1a.hex_ef.Thm_QEC_Coding_PauliSymplectic_binaryStabilizerCommonFixedQuantumCode_projector_fixed
-- name    : QEC.Coding.PauliSymplectic.binaryStabilizerCommonFixedQuantumCode_projector_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:28:19.792622+00:00
-- url     : https://prove2.me/theorems/1aef1601-8a4e-4f44-a06c-7a27c1c38490
-- title:
--   Pauli Symplectic: binary Stabilizer Common Fixed Quantum Code projector fixed
-- statement:
--   Projecting onto the constructed semantic code lands in the common fixed space.
--   This is the #131 projector-support API applied to the stabilizer fixed carrier.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L2070-L2079
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L2070-L2079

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

theorem QEC.Coding.PauliSymplectic.binaryStabilizerCommonFixedQuantumCode_projector_fixed
    (S : Set (Binary ι)) (ψ : Semantics.Qubit.QubitRegister ι) :
    ∀ P : Binary ι, P ∈ S →
      toQubitOperator P ((binaryStabilizerCommonFixedQuantumCode S).projector ψ) =
        (binaryStabilizerCommonFixedQuantumCode S).projector ψ := by sorry
