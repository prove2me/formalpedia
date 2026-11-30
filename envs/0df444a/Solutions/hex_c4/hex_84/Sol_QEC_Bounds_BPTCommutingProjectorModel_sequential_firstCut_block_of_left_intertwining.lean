-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.sequential_firstCut_block_of_left_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T15:09:28.391198+00:00
-- url     : https://prove2.me/submissions/0791c974-1b5c-45dc-8a6a-13e920a6e799

import Definitions.hex_3f.hex_36.Def_QEC_Bounds_BPTDisentangling_Joint_BlockTransport
import Definitions.hex_5c.hex_d7.Def_QEC_Bounds_BPTDisentangling_Joint_Sequential_FirstCutCore
import Theorems.hex_91.hex_89.Thm_QEC_Bounds_BPTCommutingProjectorModel_composeUnitaryTransport_conjOperator
import Theorems.hex_27.hex_0f.Thm_QEC_Bounds_BPTCommutingProjectorModel_isotypicSectorBlockTransportLeft_comp_tensorMap_left
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_41.hex_8c.Thm_QEC_Bounds_BPTCommutingProjectorModel_tensorMap_left_compression
import Theorems.hex_c0.hex_11.Thm_QEC_Bounds_BPTCommutingProjectorModel_unitaryRTensor_conj_tensorMap
import Theorems.hex_44.hex_36.Thm_QEC_Bounds_BPTCommutingProjectorModel_unitaryTransport_conj_compression_of_intertwines
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_74.hex_6e.Thm_QEC_Semantics_FiniteMatrixEntropy_log2Matrix_apply
import Theorems.hex_90.hex_7a.Thm_QEC_Semantics_FiniteMatrixEntropy_logMatrix_apply
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_0d.hex_8d.Thm_QEC_Semantics_QuditSubsystem_registerFactorizationWithReference_apply_tmul
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_52.hex_8c.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceReordering_apply_tmul
import Theorems.hex_6c.hex_00.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceTransport_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.mem_regionSubsystem_selected_iff
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.regionSubsystem_selected
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.log2Matrix_apply
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.logMatrix_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_complementCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
attribute [local simp] QEC.Semantics.FiniteSubsystem.localEmbedding_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.selectedPartialTrace_toLinearMap
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.registerFactorizationWithReference_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceReordering_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceTransport_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
namespace QEC.Bounds.BPTCommutingProjectorModel
theorem _root_.solution
    {A B B' H W N D WB NB : Type u}
    [NormedAddCommGroup A] [InnerProductSpace Complex A] [Semantics.FiniteQuantumSystem A]
    [NormedAddCommGroup B] [InnerProductSpace Complex B] [Semantics.FiniteQuantumSystem B]
    [NormedAddCommGroup B'] [InnerProductSpace Complex B'] [Semantics.FiniteQuantumSystem B']
    [NormedAddCommGroup H] [InnerProductSpace Complex H] [Semantics.FiniteQuantumSystem H]
    [NormedAddCommGroup W] [InnerProductSpace Complex W] [Semantics.FiniteQuantumSystem W]
    [NormedAddCommGroup N] [InnerProductSpace Complex N] [Semantics.FiniteQuantumSystem N]
    [NormedAddCommGroup D] [InnerProductSpace Complex D] [Semantics.FiniteQuantumSystem D]
    [NormedAddCommGroup WB] [InnerProductSpace Complex WB] [Semantics.FiniteQuantumSystem WB]
    [NormedAddCommGroup NB] [InnerProductSpace Complex NB] [Semantics.FiniteQuantumSystem NB]
    (UC : Semantics.UnitaryTransport H (Semantics.CompositeSystem W N))
    (UB : Semantics.UnitaryTransport B (Semantics.CompositeSystem WB NB))
    (i : B →ₗ[Complex] B')
    (R : Semantics.Operator
      (Semantics.CompositeSystem
        (Semantics.CompositeSystem (Semantics.CompositeSystem A B') H) D))
    (P : Semantics.Operator
      (Semantics.CompositeSystem (Semantics.CompositeSystem A B') W))
    (Q : Semantics.Operator (Semantics.CompositeSystem N D))
    (hblock :
      (isotypicSectorBlockTransportLeft (Semantics.CompositeSystem A B') H W N D UC).conjOperator R =
        TensorProduct.map P Q) :
    let K := TensorProduct.map
      (TensorProduct.map (TensorProduct.map (1 : Semantics.Operator A) i)
        (1 : Semantics.Operator H))
      (1 : Semantics.Operator D)
    let Kleft := TensorProduct.map (TensorProduct.map (1 : Semantics.Operator A) i)
      (1 : Semantics.Operator W)
    let TB := isotypicSectorBlockTransportLeft A B WB NB W UB
    let Pleft := TB.conjOperator ((LinearMap.adjoint Kleft).comp (P.comp Kleft))
    let G := composeUnitaryTransport
      (isotypicSectorBlockTransportLeft (Semantics.CompositeSystem A B) H W N D UC)
      (composeUnitaryTransport
        (unitaryRTensor TB (Semantics.CompositeSystem N D))
        (tensorAssociatorUnitary (Semantics.CompositeSystem A WB)
          (Semantics.CompositeSystem NB W) (Semantics.CompositeSystem N D)))
    G.conjOperator ((LinearMap.adjoint K).comp (R.comp K)) =
      (tensorAssociatorUnitary (Semantics.CompositeSystem A WB)
        (Semantics.CompositeSystem NB W) (Semantics.CompositeSystem N D)).conjOperator
        (TensorProduct.map Pleft Q) := by
  dsimp
  have hcompressed := unitaryTransport_conj_compression_of_intertwines
    (isotypicSectorBlockTransportLeft (Semantics.CompositeSystem A B') H W N D UC)
    (isotypicSectorBlockTransportLeft (Semantics.CompositeSystem A B) H W N D UC)
    (TensorProduct.map
      (TensorProduct.map (TensorProduct.map (1 : Semantics.Operator A) i)
        (1 : Semantics.Operator H))
      (1 : Semantics.Operator D))
      (TensorProduct.map
        (TensorProduct.map (TensorProduct.map (1 : Semantics.Operator A) i)
          (1 : Semantics.Operator W))
        (1 : Semantics.Operator (Semantics.CompositeSystem N D)))
    (isotypicSectorBlockTransportLeft_comp_tensorMap_left
      (A := Semantics.CompositeSystem A B)
      (A' := Semantics.CompositeSystem A B')
      (H := H) (W := W) (N := N) (C := D) UC
      (TensorProduct.map (1 : Semantics.Operator A) i))
    R
  rw [hblock] at hcompressed
  rw [tensorMap_left_compression] at hcompressed
  rw [composeUnitaryTransport_conjOperator,
    composeUnitaryTransport_conjOperator, hcompressed,
    unitaryRTensor_conj_tensorMap]
end QEC.Bounds.BPTCommutingProjectorModel
