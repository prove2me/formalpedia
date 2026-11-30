-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.finalAssemblyReassociatedEmbedding_compression_regionLocal_QECertTypedV3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T03:24:22.05028+00:00
-- url     : https://prove2.me/submissions/df658da4-725f-4562-aaae-b157ac2b09fe

import Definitions.hex_51.hex_a9.Def_QEC_Import_Typed_f4213f714e8dcefe_V3
import Theorems.hex_6a.hex_95.Thm_QEC_Bounds_BPTCommutingProjectorModel_finalAssemblyAssociator_symm_conj_leftMap_right_one_QECertTyped
import Theorems.hex_cf.hex_69.Thm_QEC_Bounds_BPTCommutingProjectorModel_finalAssemblyOutputEmbedding_compression_regionLocal_QECertTyped
import Theorems.hex_07.hex_68.Thm_QEC_Bounds_BPTCommutingProjectorModel_isotypicSectorBlockTransportLeft_toLinearEquiv_apply_tmul_of_apply_eq
import Theorems.hex_b2.hex_91.Thm_QEC_Bounds_BPTCommutingProjectorModel_jointBCSectorEmbeddingLeft_apply_tmul
import Theorems.hex_13.hex_8e.Thm_QEC_Bounds_BPTCommutingProjectorModel_jointBCSectorEmbeddingRight_apply_tmul
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_3b.hex_33.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul
import Theorems.hex_0f.hex_89.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul_tmul
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_3d.hex_f0.Thm_QEC_Bounds_compression_precompose_unitary_of_eq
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
set_option autoImplicit false
noncomputable section
open QEC QEC.Bounds Classical
open scoped BigOperators ComplexOrder TensorProduct
universe v
open QEC.Bounds.BPTCommutingProjectorModel
theorem _root_.solution : QEC.Bounds.BPTCommutingProjectorModel.finalAssemblyReassociatedEmbedding_compression_regionLocal_QECertTypedStatementV3.{v} := by
  intro L kappa inst M region bcomponent ccomponent nB nC hB hC WB WC UB UC A
  dsimp only [QEC.Bounds.BPTCommutingProjectorModel.finalAssemblyReassociatedEmbedding_compression_regionLocal_QECertTypedStatementV3Body, QEC.Bounds.BPTCommutingProjectorModel.finalAssemblyReassociatedEmbedding_compression_regionLocal_QECertTypedStatementV3Core]
  intro O hO Enew hEnew
  let F := M.fourFactorTransport region
  let S := Semantics.CompositeSystem (M.fourFactorA region) (WB.restrictScalars Complex)
  let N := isotypicLiftedMultiplicity.{0} nB
  let X := WC.restrictScalars Complex
  let D := Semantics.CompositeSystem (isotypicLiftedMultiplicity.{0} nC)
    (M.fourFactorD region)
  let E := M.finalAssemblyOutputEmbedding region bcomponent ccomponent WB WC UB UC
  let eSel := (M.activeSelectedEmbedding region bcomponent WB UB).toLinearMap
  let A0 : Semantics.Operator (Semantics.CompositeSystem S N) :=
    (LinearMap.adjoint eSel).comp (A.comp eSel)
  have hRaw := M.finalAssemblyOutputEmbedding_compression_regionLocal_QECertTyped
    region bcomponent ccomponent WB WC UB UC A
  calc
    (LinearMap.adjoint Enew).comp
        ((F.conjOperator ((M.regionSubsystem region).extendLocalToRegister A)).comp Enew) =
      O.symm.conjOperator
        ((LinearMap.adjoint E).comp
          ((F.conjOperator ((M.regionSubsystem region).extendLocalToRegister A)).comp E)) := by
            apply compression_precompose_unitary_of_eq O E Enew
            exact hEnew
    _ = O.symm.conjOperator
        (TensorProduct.map A0 (1 : Semantics.Operator (Semantics.CompositeSystem X D))) := by
          apply congrArg O.symm.conjOperator
          exact hRaw
    _ = TensorProduct.map (TensorProduct.map A0 (1 : Semantics.Operator X))
        (1 : Semantics.Operator D) := by
          subst O
          apply M.finalAssemblyAssociator_symm_conj_leftMap_right_one_QECertTyped
            (nB := nB) (nC := nC) region WB WC
