-- Prove2me | solution 1 for QEC.Coding.BDL26ReplacementEmbedding.pathStrip_boundaryUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T21:38:02.744091+00:00
-- url     : https://prove2.me/submissions/6506548e-85f7-4044-b886-4c463f60a217

import Definitions.hex_eb.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbedding
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_c7.hex_80.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbeddingCoordinates
import Theorems.hex_7f.hex_6a.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_diagonal
import Theorems.hex_a4.hex_e5.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_bottom
import Theorems.hex_6e.hex_df.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_left
import Theorems.hex_8a.hex_85.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_right
import Theorems.hex_77.hex_df.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_top
import Theorems.hex_5a.hex_28.Thm_QEC_Coding_BDL26ReplacementEmbedding_lower_last_normalized
import Theorems.hex_ae.hex_37.Thm_QEC_Coding_BDL26ReplacementEmbedding_upper_last_normalized
import Theorems.hex_7f.hex_88.Thm_QEC_Coding_BDL26ReplacementEmbedding_pathStripFaceQ1_fine
import Theorems.hex_ef.hex_5c.Thm_QEC_Coding_BDL26ReplacementEmbedding_pathStripFaceX_fine
import Theorems.hex_d6.hex_2a.Thm_QEC_Coding_BDL26ReplacementEmbedding_pathStripFaceQ0_fine
import Theorems.hex_9b.hex_ac.Thm_QEC_Coding_BDL26ReplacementEmbedding_pathStripFaceZ_fine
import Theorems.hex_99.hex_77.Thm_QEC_Coding_BDL26ReplacementEmbedding_gridEndpoint_val_add
import Theorems.hex_47.hex_9d.Thm_QEC_Coding_BDL26ReplacementEmbedding_two_complement_val
import Theorems.hex_d8.hex_e0.Thm_QEC_Coding_BDL26ReplacementEmbedding_TriangleWidthAtLeast_swap
import Theorems.hex_0d.hex_c9.Thm_QEC_Coding_BDL26ReplacementEmbedding_rawFineInteger_interior
import Theorems.hex_f1.hex_ca.Thm_QEC_Coding_BDL26ReplacementEmbedding_rawFineInteger_last
import Theorems.hex_35.hex_92.Thm_QEC_Coding_BDL26ReplacementEmbedding_BoundaryUnit_swap
import Theorems.hex_0e.hex_cd.Thm_QEC_Coding_BDL26ReplacementEmbedding_fineQuadrant_boundaryUnit
import Theorems.hex_da.hex_52.Thm_QEC_Coding_BDL26DecodingGraph_correctionRegion_mem
import Theorems.hex_d0.hex_84.Thm_QEC_Coding_BDL26DecodingGraph_syndromeRegion_mem
import Theorems.hex_e5.hex_66.Thm_QEC_Coding_BDL26FiniteAlternatingCore_alternatingCarrier_zero
import Theorems.hex_11.hex_36.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRx_source_val
import Theorems.hex_11.hex_36.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRx_target_val
import Theorems.hex_46.hex_0c.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRz_source_val
import Theorems.hex_ce.hex_63.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRz_target_val
import Theorems.hex_b2.hex_cf.Thm_QEC_Coding_BDL26FiniteTannerSquare_OddScale_two_half_add_one
import Theorems.hex_98.hex_91.Thm_QEC_Coding_BDL26FiniteTannerSquare_doubleCylinderEndInclusion_apply
import Theorems.hex_8e.hex_d6.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzFace_card
import Theorems.hex_80.hex_88.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzQ_card
import Theorems.hex_59.hex_75.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzX_card
import Theorems.hex_51.hex_18.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzZ_card
import Theorems.hex_04.hex_bd.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0DoubleCylinderEdge_card
import Theorems.hex_53.hex_62.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0DoubleCylinderVertex_card
import Theorems.hex_64.hex_79.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0StarEdge_card
import Theorems.hex_42.hex_69.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0StarVertex_card
import Theorems.hex_3c.hex_79.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0SubdivisionEdge_card
import Theorems.hex_82.hex_ec.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0SubdivisionVertex_card
import Theorems.hex_81.hex_58.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4DoubleCylinderEdge_card
import Theorems.hex_24.hex_3c.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4DoubleCylinderVertex_card
import Theorems.hex_e7.hex_d3.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4StarEdge_card
import Theorems.hex_e5.hex_44.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4StarVertex_card
import Theorems.hex_78.hex_3a.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4SubdivisionEdge_card
import Theorems.hex_43.hex_cb.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4SubdivisionVertex_card
import Theorems.hex_c9.hex_c0.Thm_QEC_Coding_BDL26TannerLocalRegularity_qDoubleCylinderEndRestriction_apply
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_cc.hex_7c.Thm_QEC_Coding_MultiscaleDecoder_historicalZeroSyndromeInput_supportFitsRadiusTwo
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_c0.hex_85.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_interactionLength_sym2_mk
import Theorems.hex_45.hex_cc.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_63.hex_5a.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_diag_not_mem_fixedGeneratorInteractions
import Theorems.hex_9e.hex_ab.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
import Theorems.hex_1f.hex_70.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_4a.hex_89.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorOperator_adjoint_eq_self
import Theorems.hex_1e.hex_6a.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorSupport_eq_support
import Theorems.hex_fd.hex_82.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_term_adjoint_eq_self
import Theorems.hex_8e.hex_16.Thm_QEC_Coding_dualChainComplex_boundary1
import Theorems.hex_f5.hex_f0.Thm_QEC_Coding_dualChainComplex_boundary2
import Theorems.hex_c4.hex_f5.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_stop
import Theorems.hex_35.hex_29.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridCellQubits_iff
import Theorems.hex_96.hex_14.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridOccupiedCells_iff
import Theorems.hex_27.hex_68.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_qubitsInRectangle_iff
import Theorems.hex_78.hex_fd.Thm_QEC_Locality_centeredRectangleClippedGrowthRadius_zero
import Theorems.hex_43.hex_40.Thm_QEC_Locality_mem_centeredRectangleQubits_iff
import Theorems.hex_b8.hex_cf.Thm_QEC_Locality_mem_longInteractionEndpointQubits_iff
import Theorems.hex_7a.hex_45.Thm_QEC_Locality_mem_longNeighborsOf_iff
import Theorems.hex_3d.hex_e8.Thm_QEC_Locality_mem_squareQubits_iff
import Theorems.hex_c9.hex_3a.Thm_QEC_Locality_squareGrowthRadius_succ_sub
import Theorems.hex_11.hex_7e.Thm_QEC_Locality_squareGrowthRadius_zero
import Theorems.hex_81.hex_5a.Thm_QEC_QLDPC_CheckIncidence_mem_checkSupport
import Theorems.hex_70.hex_b2.Thm_QEC_QLDPC_CheckIncidence_mem_variableSupport
import Theorems.hex_6f.hex_d0.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inl
import Theorems.hex_56.hex_1b.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inr
import Theorems.hex_60.hex_55.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inl
import Theorems.hex_d6.hex_a3.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inr
import Theorems.hex_de.hex_26.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_eq_checkSupport
import Theorems.hex_5f.hex_32.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inl
import Theorems.hex_e8.hex_fb.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inr
import Theorems.hex_65.hex_ff.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inl
import Theorems.hex_60.hex_4a.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inr
import Theorems.hex_3e.hex_35.Thm_QEC_QLDPC_mem_chainComplexCSSRowChecks
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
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
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.BDL26DecodingGraph.correctionRegion_mem
attribute [local simp] QEC.Coding.BDL26DecodingGraph.syndromeRegion_mem
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.alternatingCarrier_zero
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_source_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_target_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_source_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_target_val
attribute [local simp] QEC.Coding.BDL26FiniteTannerSquare.doubleCylinderEndInclusion_apply
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzFace_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzQ_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzX_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzZ_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0StarEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0StarVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0SubdivisionEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0SubdivisionVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4DoubleCylinderEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4DoubleCylinderVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4StarEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4StarVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4SubdivisionEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4SubdivisionVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.qDoubleCylinderEndRestriction_apply
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.MultiscaleDecoder.historicalZeroSyndromeInput_supportFitsRadiusTwo
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.interactionLength_sym2_mk
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_diag_not_mem_fixedGeneratorInteractions
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorOperator_adjoint_eq_self
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorSupport_eq_support
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.term_adjoint_eq_self
attribute [local simp] QEC.Coding.dualChainComplex_boundary1
attribute [local simp] QEC.Coding.dualChainComplex_boundary2
attribute [local simp] QEC.Locality.MarkedSeparatorSpine.exposedSide_stop
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridCellQubits_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridOccupiedCells_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_qubitsInRectangle_iff
attribute [local simp] QEC.Locality.centeredRectangleClippedGrowthRadius_zero
attribute [local simp] QEC.Locality.mem_centeredRectangleQubits_iff
attribute [local simp] QEC.Locality.mem_longInteractionEndpointQubits_iff
attribute [local simp] QEC.Locality.mem_longNeighborsOf_iff
attribute [local simp] QEC.Locality.mem_squareQubits_iff
attribute [local simp] QEC.Locality.squareGrowthRadius_succ_sub
attribute [local simp] QEC.Locality.squareGrowthRadius_zero
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_checkSupport
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_variableSupport
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inr
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_eq_checkSupport
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inr
attribute [local simp] QEC.QLDPC.mem_chainComplexCSSRowChecks
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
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
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_diagonal
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_bottom
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_left
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_right
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_top
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.lower_last_normalized
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.upper_last_normalized
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.two_complement_val
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.rawFineInteger_interior
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.rawFineInteger_last
section
namespace QEC.Coding.BDL26ReplacementEmbedding
open scoped InnerProductSpace
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26QuantitativeBounds
noncomputable section PointMaps
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
end PointMaps
noncomputable section TriangleFrame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end TriangleFrame
section AnchorGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end AnchorGeometry
noncomputable section WidthArea
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end WidthArea
section WidthPacking
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end WidthPacking
noncomputable section GridCornerBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end GridCornerBounds
section MaterializedSlots
end MaterializedSlots
noncomputable section ActualSlotCharging
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
end ActualSlotCharging
section ActualHitReindexing
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
end ActualHitReindexing
noncomputable section PathStripFineCoordinates
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
end PathStripFineCoordinates
noncomputable section PathStripUpperFineCoordinates
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
end PathStripUpperFineCoordinates
section LabeledTrianglePacking
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end LabeledTrianglePacking
noncomputable section PlanarFineCorners
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end PlanarFineCorners
noncomputable section IncomingTriangles
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end IncomingTriangles
section WidthPermutation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end WidthPermutation
noncomputable section ActualPositiveFaces
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ActualPositiveFaces
section ActualTriangleIndices
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ActualTriangleIndices
section FineTriangleAssignment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end FineTriangleAssignment
section FineHitMetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end FineHitMetric
noncomputable section PositiveImageBridge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem endpoint_coordinate (S : OddScale) (i : Fin S.half)
    (a : BDL26FiniteTannerSquare.Two) :
    (((2 * (i.val : ℤ) + a.val + a.val : ℤ) : ℝ) / S.ell) =
      2 * ((gridEndpoint i a).val : ℝ) / S.ell := by
  rw [gridEndpoint_val_add]
  push_cast
  ring
private theorem midpoint_coordinate (S : OddScale) (i : Fin S.half)
    (a : BDL26FiniteTannerSquare.Two) :
    (((2 * (i.val : ℤ) + a.val + (1 - a).val : ℤ) : ℝ) / S.ell) =
      (2 * (i.val : ℝ) + 1) / S.ell := by
  fin_cases a <;> norm_num <;> ring
private theorem last_upper_coordinate (S : OddScale) :
    (((2 * (S.half : ℤ) + 1 : ℤ) : ℝ) / S.ell) = 1 := by
  have h : 2 * (S.half : ℝ) + 1 = S.ell := by exact_mod_cast S.two_half_add_one
  have hp : (S.ell : ℝ) ≠ 0 := by have := S.three_le; exact_mod_cast (by omega : S.ell ≠ 0)
  push_cast
  rw [h, div_self hp]
private theorem last_upper_real (S : OddScale) :
    (2 * (S.half : ℝ) + 1) / S.ell = 1 := by
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one] using
    last_upper_coordinate S
end PositiveImageBridge
section ActualPositiveWitness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ActualPositiveWitness
section ActualPositivePacking
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ActualPositivePacking
noncomputable section ActualPositiveSelection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ActualPositiveSelection
section ActualPositiveDensity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ActualPositiveDensity
section ActualFullDensity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ActualFullDensity
section RZDensityGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end RZDensityGeometry
section RZDensityCount
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end RZDensityCount
section FineEdgeLength
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end FineEdgeLength
section AdmissibleReplacementScale
end AdmissibleReplacementScale
section RoundedRZDensity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end RoundedRZDensity
section FaceBoundaryUnit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end FaceBoundaryUnit
section SeamBoundaryUnit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end SeamBoundaryUnit
section AllFaceBoundaryUnit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end AllFaceBoundaryUnit
section GlobalRXEdgeLength
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end GlobalRXEdgeLength
section GlobalRZEdgeLength
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end GlobalRZEdgeLength
section AffineBoundaryGluing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end AffineBoundaryGluing
noncomputable section ConstructedLocalMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ConstructedLocalMap
section RoundedConstructedLocalMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end RoundedConstructedLocalMap
section ConstructedDegreeBounds
open BDL26BoundedValence
end ConstructedDegreeBounds
section CanonicalReplacementHandoff
open BDL26BoundedValence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end CanonicalReplacementHandoff
noncomputable section IntrinsicLocalCompatibility
open BDL26DecodingGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end IntrinsicLocalCompatibility
section LocalFaceRestriction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end LocalFaceRestriction
section IntrinsicFaceDensity
variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end IntrinsicFaceDensity
end QEC.Coding.BDL26ReplacementEmbedding
end

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26ReplacementEmbedding
open scoped InnerProductSpace
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26QuantitativeBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace QEC.Coding.BDL26ReplacementEmbedding
theorem _root_.solution (P : TannerSquarePresentation) (S : OddScale)
    (J : Vertex P → E) {lower width : ℝ} (hgeo : IncomingFaceGeometry P S J lower width)
    (f : P.Face) (copy : BDL26FiniteTannerSquare.Two) (i : Fin S.half)
    (a : BDL26FiniteTannerSquare.Two) :
    rxFaceBoundaryUnit P S J (pathStripFace P S f 0 copy i a) := by
  have h := (fineQuadrant_boundaryUnit P S J hgeo f (2 * S.half) (2 * i.val + a.val) 0 a).swap
  unfold rxFaceBoundaryUnit
  rw [pathStripFaceX_fine, pathStripFaceQ0_fine, pathStripFaceQ1_fine, pathStripFaceZ_fine]
  simp only [faceFineCorner, foldedGridPoint,
    show (1 - (0 : BDL26FiniteTannerSquare.Two)) = 1 from rfl,
    Fin.val_zero, Fin.val_one, add_zero, endpoint_coordinate, midpoint_coordinate] at h
  norm_num only [Nat.cast_zero, Nat.cast_one, Int.cast_zero, Int.cast_one,
    add_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h
  simpa only [facePoint, contractionRatio, last_upper_real] using h
end QEC.Coding.BDL26ReplacementEmbedding
