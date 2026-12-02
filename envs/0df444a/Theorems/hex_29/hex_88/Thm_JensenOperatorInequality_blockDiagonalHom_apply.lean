-- Prove2me | Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
-- name    : JensenOperatorInequality.blockDiagonalHom_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:50.345742+00:00
-- url     : https://prove2.me/theorems/29885199-3c07-5466-9dc1-ff41a9dadea1
-- title:
--   Jensen Operator Inequality: block Diagonal Hom apply
-- statement:
--   The Jensen Operator Inequality construction uses the block Diagonal Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L139-L141
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L139-L141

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

theorem JensenOperatorInequality.blockDiagonalHom_apply (p : QuantumState.B ℋ × QuantumState.B ℋ) :
    blockDiagonalHom (ℋ := ℋ) p = blockDiagonal (ℋ := ℋ) p.1 p.2 := by sorry

attribute [defeq] JensenOperatorInequality.blockDiagonalHom_apply
