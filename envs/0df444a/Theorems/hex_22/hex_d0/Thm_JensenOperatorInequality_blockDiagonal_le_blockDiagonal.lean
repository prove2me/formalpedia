-- Prove2me | Theorems.hex_22.hex_d0.Thm_JensenOperatorInequality_blockDiagonal_le_blockDiagonal
-- name    : JensenOperatorInequality.blockDiagonal_le_blockDiagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:53.856162+00:00
-- url     : https://prove2.me/theorems/22d029e2-c61a-56f3-91d4-dd9ed2f9abb4
-- title:
--   Jensen Operator Inequality: block Diagonal le block Diagonal
-- statement:
--   The block diagonal construction is monotone in both diagonal blocks.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L206-L216
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L206-L216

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
omit [Nontrivial ℋ]

theorem JensenOperatorInequality.blockDiagonal_le_blockDiagonal {A C B D : QuantumState.B ℋ} (hAC : A ≤ C) (hBD : B ≤ D) :
    blockDiagonal (ℋ := ℋ) A B ≤ blockDiagonal (ℋ := ℋ) C D := by sorry
