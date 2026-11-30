-- Prove2me | solution 1 for QEC.Coding.PauliSymplectic.matrixElement_eq_phase_mul_inner_of_relative_vector_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:34:06.88295+00:00
-- url     : https://prove2.me/submissions/af7b733e-dda2-4e08-886f-2ccfda6ba0e9

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Theorems.hex_ad.hex_5f.Thm_QEC_Coding_PauliSymplectic_toQubitOperator_eq_phase_smul_id_of_vector_eq_zero
import Theorems.hex_29.hex_1d.Thm_QEC_Coding_PauliSymplectic_toQubitOperator_binaryMul
import Theorems.hex_f1.hex_61.Thm_QEC_Coding_PauliSymplectic_toQubitOperator_binaryDagger
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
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
namespace QEC.Coding.PauliSymplectic
theorem _root_.solution
    {E F : Binary ι}
    (hx : (binaryMul (binaryDagger E) F).vector.xPart = 0)
    (hz : (binaryMul (binaryDagger E) F).vector.zPart = 0)
    {ψ φ : Semantics.Qubit.QubitRegister ι} :
    inner Complex (toQubitOperator E ψ) (toQubitOperator F φ) =
      binaryPhaseScalar (binaryMul (binaryDagger E) F).phase * inner Complex ψ φ := by
  let R := binaryMul (binaryDagger E) F
  have hrelInner :
      inner Complex (toQubitOperator E ψ) (toQubitOperator F φ) =
        inner Complex ψ (toQubitOperator R φ) := by
    calc
      inner Complex (toQubitOperator E ψ) (toQubitOperator F φ) =
          inner Complex ψ (LinearMap.adjoint (toQubitOperator E) (toQubitOperator F φ)) := by
            simpa using
              (LinearMap.adjoint_inner_right (𝕜 := Complex) (toQubitOperator E) ψ
                (toQubitOperator F φ)).symm
      _ = inner Complex ψ (toQubitOperator (binaryDagger E) (toQubitOperator F φ)) := by
            rw [← toQubitOperator_binaryDagger E]
      _ = inner Complex ψ ((toQubitOperator (binaryDagger E) * toQubitOperator F) φ) := by
            simp [Module.End.mul_apply]
      _ = inner Complex ψ (toQubitOperator R φ) := by
            rw [← toQubitOperator_binaryMul (binaryDagger E) F]
  have hphase :
      toQubitOperator R =
        binaryPhaseScalar R.phase •
          (1 : Semantics.Operator (Semantics.Qubit.QubitRegister ι)) :=
    toQubitOperator_eq_phase_smul_id_of_vector_eq_zero
      (P := R) (by simpa [R] using hx) (by simpa [R] using hz)
  calc
    inner Complex (toQubitOperator E ψ) (toQubitOperator F φ) =
        inner Complex ψ (toQubitOperator R φ) := hrelInner
    _ = inner Complex ψ
        ((binaryPhaseScalar R.phase •
          (1 : Semantics.Operator (Semantics.Qubit.QubitRegister ι))) φ) := by
          rw [hphase]
    _ = binaryPhaseScalar R.phase * inner Complex ψ φ := by
          simp
end QEC.Coding.PauliSymplectic
