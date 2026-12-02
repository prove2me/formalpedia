-- Prove2me | Theorems.hex_33.hex_fe.Thm_JensenOperatorInequality_blockOp_mul_blockDiagonal_zero_right
-- name    : JensenOperatorInequality.blockOp_mul_blockDiagonal_zero_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:33.531178+00:00
-- url     : https://prove2.me/theorems/33feaad1-3f4a-53ee-b7cf-7dd2744bf797
-- title:
--   Jensen Operator Inequality: block Op mul block Diagonal zero right
-- statement:
--   The Jensen Operator Inequality construction uses the block Op mul block Diagonal zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L293-L303
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L293-L303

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
omit [CompleteSpace ℋ] [Nontrivial ℋ]

theorem JensenOperatorInequality.blockOp_mul_blockDiagonal_zero_right
    (P00 P01 P10 P11 A Q00 Q01 Q10 Q11 : QuantumState.B ℋ) :
    blockOp (ℋ := ℋ) P00 P01 P10 P11 * blockDiagonal (ℋ := ℋ) 0 A *
        blockOp (ℋ := ℋ) Q00 Q01 Q10 Q11 =
      blockOp (ℋ := ℋ)
        (P01 * A * Q10)
        (P01 * A * Q11)
        (P11 * A * Q10)
        (P11 * A * Q11) := by sorry
