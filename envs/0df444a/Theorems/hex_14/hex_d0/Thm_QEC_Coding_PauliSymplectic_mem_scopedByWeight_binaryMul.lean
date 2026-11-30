-- Prove2me | Theorems.hex_14.hex_d0.Thm_QEC_Coding_PauliSymplectic_mem_scopedByWeight_binaryMul
-- name    : QEC.Coding.PauliSymplectic.mem_scopedByWeight_binaryMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:22:14.104961+00:00
-- url     : https://prove2.me/theorems/14d093c8-9993-419d-99ea-1ee942b2d174
-- title:
--   Pauli Symplectic: mem scoped By Weight binary Mul
-- statement:
--   The Pauli Symplectic construction uses the mem scoped By Weight binary Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L702-L707
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L702-L707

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

theorem QEC.Coding.PauliSymplectic.mem_scopedByWeight_binaryMul {B C : Nat} {P Q : Binary ι}
    (hP : P ∈ scopedByWeight (ι := ι) B)
    (hQ : Q ∈ scopedByWeight (ι := ι) C) :
    binaryMul P Q ∈ scopedByWeight (ι := ι) (B + C) := by sorry
