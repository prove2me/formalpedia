-- Prove2me | Theorems.hex_42.hex_9a.Thm_JensenOperatorInequality_nontrivial_hsumL
-- name    : JensenOperatorInequality.nontrivial_hsumL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:35.21116+00:00
-- url     : https://prove2.me/theorems/429a3c14-310d-59e2-9f49-f772fdee0e7a
-- title:
--   Jensen Operator Inequality: nontrivial hsum L
-- statement:
--   The Jensen Operator Inequality construction uses the nontrivial hsum L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L388-L389
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L388-L389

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
omit [CompleteSpace ℋ]

theorem JensenOperatorInequality.nontrivial_hsumL : Nontrivial (QuantumState.B (HSum ℋ)) := by sorry
