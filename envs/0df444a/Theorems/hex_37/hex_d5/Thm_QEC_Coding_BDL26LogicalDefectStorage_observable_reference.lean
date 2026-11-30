-- Prove2me | Theorems.hex_37.hex_d5.Thm_QEC_Coding_BDL26LogicalDefectStorage_observable_reference
-- name    : QEC.Coding.BDL26LogicalDefectStorage.observable_reference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T20:24:50.681862+00:00
-- url     : https://prove2.me/theorems/37d594a3-bb77-42ff-bfa9-d20544ab3913
-- title:
--   BDL26 Logical Defect Storage: observable reference
-- statement:
--   The BDL26 Logical Defect Storage construction uses the observable reference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/LogicalDefectStorage.lean#L211-L213
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/LogicalDefectStorage.lean#L211-L213

import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Definitions.hex_a1.hex_41.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderGibbs
import Definitions.hex_2a.hex_0f.Def_QEC_Semantics_Dynamics_ProtectedObservableDecay
import Definitions.hex_dd.hex_f1.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectStorage
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalDefectStorage
open Classical Semantics BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase BDL26PairedDecoderChannel
open scoped BigOperators TensorProduct
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26LogicalDefectStorage._p2m_local_instance_444300d501_96
attribute [local instance] QEC.Coding.BDL26LogicalDefectStorage._p2m_local_instance_444300d501_97

theorem QEC.Coding.BDL26LogicalDefectStorage.observable_reference (beta : ℝ) (eta : DensityOperator Qubit.QubitSpace) :
    Commute (observable S n eta) (reference S n beta).toOperator := by sorry
