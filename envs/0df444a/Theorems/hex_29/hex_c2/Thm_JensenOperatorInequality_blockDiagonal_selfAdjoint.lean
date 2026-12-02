-- Prove2me | Theorems.hex_29.hex_c2.Thm_JensenOperatorInequality_blockDiagonal_selfAdjoint
-- name    : JensenOperatorInequality.blockDiagonal_selfAdjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:27.705773+00:00
-- url     : https://prove2.me/theorems/29c2c8ca-9d6f-584c-948a-273905cfd83e
-- title:
--   Jensen Operator Inequality: block Diagonal self Adjoint
-- statement:
--   The Jensen Operator Inequality construction uses the block Diagonal self Adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L381-L385
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L381-L385

import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
set_option autoImplicit true
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_46
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_47
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_306
omit [Nontrivial ℋ]

theorem JensenOperatorInequality.blockDiagonal_selfAdjoint {A B : QuantumState.B ℋ}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (blockDiagonal (ℋ := ℋ) A B) := by sorry
