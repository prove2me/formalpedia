-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.polynomialEval_evaluate_selectedFourthANFWord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:58:06.373623+00:00
-- url     : https://prove2.me/submissions/a5c63aeb-c2c8-43e8-93e3-18c13abdcf51

import Definitions.hex_51.hex_6c.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Field
import Definitions.hex_8c.hex_a7.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Evaluation
import Theorems.hex_92.hex_7d.Thm_QEC_Coding_Why24AppendixANF_polynomialEval_evaluate_linearANFWord
import Theorems.hex_a2.hex_11.Thm_QEC_Coding_Why24AppendixANF_selectedCoordinates_symm_eq_sum
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_f3.hex_ee.Thm_QEC_Coding_Why24AppendixANF_polynomialEval_selectedBasisFourthWord
import Theorems.hex_7e.hex_c7.Thm_QEC_Coding_Why24BooleanANF_evaluate_generator
import Theorems.hex_c2.hex_38.Thm_QEC_Coding_Why24BooleanANF_generator_mul_self
import Theorems.hex_cf.hex_59.Thm_QEC_Coding_why24QuditZ_apply
import Theorems.hex_b1.hex_35.Thm_QEC_Coding_why24U_apply
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.Why24BooleanANF.evaluate_generator
attribute [local simp] QEC.Coding.Why24BooleanANF.generator_mul_self
attribute [local simp] QEC.Coding.why24QuditZ_apply
attribute [local simp] QEC.Coding.why24U_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


section
noncomputable section
namespace QEC.Coding.Why24AppendixANF
open scoped BigOperators
open Why24BooleanANF
private theorem bit_smul_square (bit : ZMod 2) (value : F1024) :
    (bit • value) ^ 2 = bit • value ^ 2 := by
  simp only [Algebra.smul_def, mul_pow, ← map_pow]
  rw [ZMod.pow_card]
private theorem sum_bit_smul_square (word : Word) (values : Fin 10 → F1024) :
    (∑ selected : Fin 10, word selected • values selected) ^ 2 =
      ∑ selected : Fin 10, word selected • values selected ^ 2 := by
  calc
    (∑ selected : Fin 10, word selected • values selected) ^ 2 =
        ∑ selected : Fin 10, (word selected • values selected) ^ 2 := by
          simpa using
            (sum_pow_char (R := F1024) (p := 2)
              (Finset.univ : Finset (Fin 10))
              (fun selected => word selected • values selected))
    _ = ∑ selected : Fin 10, word selected • values selected ^ 2 := by
      apply Finset.sum_congr rfl
      intro selected _
      exact bit_smul_square (word selected) (values selected)
end QEC.Coding.Why24AppendixANF
end
end

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
open scoped BigOperators
open Why24BooleanANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution (word : Word) :
    polynomialEval (fun power => evaluate word (selectedFourthANFWord power)) =
      (f1024SelectedCoordinates.symm word) ^ 4 := by
  rw [selectedFourthANFWord, polynomialEval_evaluate_linearANFWord]
  simp_rw [polynomialEval_selectedBasisFourthWord]
  calc
    (∑ selected : Fin 10,
        word selected • f1024SelectedSelfDualBasis selected ^ 4) =
        (∑ selected : Fin 10,
          word selected • f1024SelectedSelfDualBasis selected ^ 2) ^ 2 := by
            rw [sum_bit_smul_square]
            apply Finset.sum_congr rfl
            intro selected _
            congr 1
            ring
    _ = ((∑ selected : Fin 10,
          word selected • f1024SelectedSelfDualBasis selected) ^ 2) ^ 2 := by
            congr 1
            exact (sum_bit_smul_square word
              (fun selected => f1024SelectedSelfDualBasis selected)).symm
    _ = (f1024SelectedCoordinates.symm word) ^ 4 := by
      rw [← selectedCoordinates_symm_eq_sum]
      ring
end QEC.Coding.Why24AppendixANF
