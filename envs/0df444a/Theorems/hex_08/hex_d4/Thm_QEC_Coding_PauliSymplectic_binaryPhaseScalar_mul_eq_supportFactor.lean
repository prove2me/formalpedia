-- Prove2me | Theorems.hex_08.hex_d4.Thm_QEC_Coding_PauliSymplectic_binaryPhaseScalar_mul_eq_supportFactor
-- name    : QEC.Coding.PauliSymplectic.binaryPhaseScalar_mul_eq_supportFactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:21:49.347291+00:00
-- url     : https://prove2.me/theorems/08d4386c-d9c4-46d6-acd8-0077b1e71559
-- title:
--   Pauli Symplectic: binary Phase Scalar mul eq support Factor
-- statement:
--   The Pauli Symplectic construction uses the binary Phase Scalar mul eq support Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L561-L572
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L561-L572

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

theorem QEC.Coding.PauliSymplectic.binaryPhaseScalar_mul_eq_supportFactor (x z : Word (ZMod 2) ι) (i : ι) :
    binaryPhaseScalar (x i * z i) =
      (if i ∈ binarySupport z then
        if i ∈ binarySupport x then (-1 : Complex) else 1
      else 1) := by sorry
