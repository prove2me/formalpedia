-- Prove2me | solution 1 for QEC.Coding.BDL26NativePresentationGenerator.output_space
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T00:49:39.214726+00:00
-- url     : https://prove2.me/submissions/f6c0f31a-43f1-49a2-9cd6-872173374e4a

import Definitions.hex_5e.hex_a9.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_InputSize
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_45.hex_c4.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_SeedEmbedding
import Definitions.hex_34.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_NativePresentationGenerator
import Theorems.hex_13.hex_76.Thm_QEC_Coding_BDL26NativePresentationGenerator_dedupQ_length_le
import Theorems.hex_b3.hex_38.Thm_QEC_Coding_BDL26NativePresentationGenerator_seedRowsQ_length
import Theorems.hex_7d.hex_6c.Thm_QEC_Coding_BDL26NativePresentationGenerator_carrier_counts
import Theorems.hex_fc.hex_50.Thm_QEC_Coding_BDL26BoundedValence_state_boundedValence
import Theorems.hex_20.hex_e7.Thm_QEC_Coding_BDL26CSSDaviesLocality_coupling_x
import Theorems.hex_52.hex_2b.Thm_QEC_Coding_BDL26CSSDaviesLocality_coupling_y
import Theorems.hex_a2.hex_ab.Thm_QEC_Coding_BDL26CSSDaviesLocality_coupling_z
import Theorems.hex_ee.hex_d7.Thm_QEC_Coding_BDL26CSSHamiltonian_check_hermitian
import Theorems.hex_8e.hex_d4.Thm_QEC_Coding_BDL26CSSHamiltonian_mem_x_checkSupport
import Theorems.hex_a5.hex_96.Thm_QEC_Coding_BDL26CSSHamiltonian_mem_z_checkSupport
import Theorems.hex_da.hex_52.Thm_QEC_Coding_BDL26DecodingGraph_correctionRegion_mem
import Theorems.hex_d0.hex_84.Thm_QEC_Coding_BDL26DecodingGraph_syndromeRegion_mem
import Theorems.hex_e5.hex_66.Thm_QEC_Coding_BDL26FiniteAlternatingCore_alternatingCarrier_zero
import Theorems.hex_11.hex_36.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRx_source_val
import Theorems.hex_11.hex_36.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRx_target_val
import Theorems.hex_46.hex_0c.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRz_source_val
import Theorems.hex_ce.hex_63.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRz_target_val
import Theorems.hex_b2.hex_cf.Thm_QEC_Coding_BDL26FiniteTannerSquare_OddScale_two_half_add_one
import Theorems.hex_98.hex_91.Thm_QEC_Coding_BDL26FiniteTannerSquare_doubleCylinderEndInclusion_apply
import Theorems.hex_0e.hex_d5.Thm_QEC_Coding_BDL26QuantitativeBounds_nextState_qubit_card_lower
import Theorems.hex_a4.hex_b8.Thm_QEC_Coding_BDL26QuantitativeBounds_state_qubit_card_lower
import Theorems.hex_99.hex_4c.Thm_QEC_Coding_BDL26RXLocalReplacement_xLocalWordPush_single
import Theorems.hex_8e.hex_d6.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzFace_card
import Theorems.hex_80.hex_88.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzQ_card
import Theorems.hex_59.hex_75.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzX_card
import Theorems.hex_51.hex_18.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzZ_card
import Theorems.hex_f3.hex_8f.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_map2Coord_canonicalBasis
import Theorems.hex_63.hex_2a.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_tannerCoboundary0_canonicalBasis_apply
import Theorems.hex_14.hex_b2.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_tannerCoboundary1_canonicalBasis_apply
import Theorems.hex_0d.hex_85.Thm_QEC_Coding_BDL26RandomPerturbation_centerExpr_eval
import Theorems.hex_0a.hex_3d.Thm_QEC_Coding_BDL26RandomPerturbation_input_labels_le_qubits
import Theorems.hex_b3.hex_d1.Thm_QEC_Coding_BDL26RandomPerturbation_vertexExpr_eval
import Theorems.hex_c1.hex_fd.Thm_QEC_Coding_BDL26RandomSeedEmbedding_seedPoint_eq_zero
import Theorems.hex_18.hex_21.Thm_QEC_Coding_BDL26RandomSeedEmbedding_seed_physical_zero
import Theorems.hex_a4.hex_e5.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_bottom
import Theorems.hex_7f.hex_6a.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_diagonal
import Theorems.hex_6e.hex_df.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_left
import Theorems.hex_8a.hex_85.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_right
import Theorems.hex_77.hex_df.Thm_QEC_Coding_BDL26ReplacementEmbedding_foldedSquare_top
import Theorems.hex_5a.hex_28.Thm_QEC_Coding_BDL26ReplacementEmbedding_lower_last_normalized
import Theorems.hex_0d.hex_c9.Thm_QEC_Coding_BDL26ReplacementEmbedding_rawFineInteger_interior
import Theorems.hex_f1.hex_ca.Thm_QEC_Coding_BDL26ReplacementEmbedding_rawFineInteger_last
import Theorems.hex_47.hex_9d.Thm_QEC_Coding_BDL26ReplacementEmbedding_two_complement_val
import Theorems.hex_ae.hex_37.Thm_QEC_Coding_BDL26ReplacementEmbedding_upper_last_normalized
import Theorems.hex_70.hex_f7.Thm_QEC_Coding_BDL26ReplacementSupport_fiberPart_apply
import Theorems.hex_81.hex_17.Thm_QEC_Coding_BDL26ReplacementSupport_rxQOutgoing_nonincident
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
import Theorems.hex_31.hex_d6.Thm_QEC_Coding_BDL26XLocalConnectingWeight_copiedQ_image_copy
import Theorems.hex_b9.hex_34.Thm_QEC_Coding_BDL26XLocalConnectingWeight_copiedQ_image_vertical
import Theorems.hex_10.hex_dc.Thm_QEC_Coding_BDL26XLocalConnectingWeight_verticalZ_image_copy
import Theorems.hex_8a.hex_d5.Thm_QEC_Coding_BDL26XLocalConnectingWeight_verticalZ_image_vertical
import Theorems.hex_bc.hex_17.Thm_QEC_Coding_CSSGibbs_badProjector_adjoint
import Theorems.hex_55.hex_b6.Thm_QEC_Coding_CSSGibbs_bitOutcome_one
import Theorems.hex_d1.hex_b6.Thm_QEC_Coding_CSSGibbs_bitOutcome_sign
import Theorems.hex_e7.hex_49.Thm_QEC_Coding_CSSGibbs_bitOutcome_zero
import Theorems.hex_e8.hex_31.Thm_QEC_Coding_CSSGibbs_hermitian_cssX
import Theorems.hex_d9.hex_04.Thm_QEC_Coding_CSSGibbs_hermitian_cssZ
import Theorems.hex_3c.hex_f4.Thm_QEC_Coding_CSSGibbs_hermitian_row
import Theorems.hex_7f.hex_b6.Thm_QEC_Coding_CSSGibbs_projector_adjoint
import Theorems.hex_cb.hex_f3.Thm_QEC_Coding_CSSGibbs_projector_square
import Theorems.hex_a5.hex_93.Thm_QEC_Coding_CSSGibbs_realizableEmbedding_apply
import Theorems.hex_65.hex_bb.Thm_QEC_Coding_CSSGibbs_row_adjoint
import Theorems.hex_fb.hex_40.Thm_QEC_Coding_CSSGibbs_syndromeOutcome_apply
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_b8.hex_6c.Thm_QEC_Coding_ClassicalWeightReduction_boundary_single
import Theorems.hex_17.hex_8d.Thm_QEC_Coding_ClassicalWeightReduction_linearMapOfBasisImages_single
import Theorems.hex_19.hex_ca.Thm_QEC_Coding_ClassicalWeightReduction_originalBoundary_single
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_57.hex_91.Thm_QEC_Coding_MultiscaleDecoder_RZCoarseGraining_coarseSyndrome_coe
import Theorems.hex_cc.hex_7c.Thm_QEC_Coding_MultiscaleDecoder_historicalZeroSyndromeInput_supportFitsRadiusTwo
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_9f.hex_cd.Thm_QEC_Coding_PauliSymplectic_jointStabilizerConditionalDensity_toOperator
import Theorems.hex_f0.hex_b1.Thm_QEC_Coding_PauliSymplectic_jointStabilizerInstrument_kraus
import Theorems.hex_78.hex_f2.Thm_QEC_Coding_PauliSymplectic_jointStabilizerInstrument_observe
import Theorems.hex_16.hex_89.Thm_QEC_Coding_PauliSymplectic_stabilizerConditionalDensity_toOperator
import Theorems.hex_9a.hex_91.Thm_QEC_Coding_PauliSymplectic_stabilizerInstrument_kraus
import Theorems.hex_49.hex_58.Thm_QEC_Coding_PauliSymplectic_stabilizerInstrument_observe
import Theorems.hex_fe.hex_e4.Thm_QEC_Coding_PauliSymplectic_toHermitianQubitOperator_apply
import Theorems.hex_02.hex_ff.Thm_QEC_Coding_PauliSymplectic_toHermitianQubitOperator_binaryOne
import Theorems.hex_e2.hex_83.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_advance_of_mem
import Theorems.hex_5f.hex_c1.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_advance_of_notMem
import Theorems.hex_04.hex_a1.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_mem_closedNeighbors
import Theorems.hex_16.hex_a4.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_nil_mem_witnessPaths
import Theorems.hex_7b.hex_a3.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_occurrenceHistory_length
import Theorems.hex_5c.hex_48.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_witnessPartition_zero
import Theorems.hex_c6.hex_e6.Thm_QEC_Coding_ProbabilisticConstruction_SphericalCap_axialEquiv_fst
import Theorems.hex_06.hex_0b.Thm_QEC_Coding_ProbabilisticConstruction_SphericalCap_axialEquiv_snd_apply
import Theorems.hex_0f.hex_f1.Thm_QEC_Coding_ProbabilisticConstruction_SphericalCap_barycenterMap_apply
import Theorems.hex_84.hex_f6.Thm_QEC_Coding_ProbabilisticConstruction_avoid_empty
import Theorems.hex_9b.hex_17.Thm_QEC_Coding_ProbabilisticConstruction_avoid_insert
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
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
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
import Theorems.hex_dd.hex_e3.Thm_QEC_Semantics_Davies_entry_diagonal_mul
import Theorems.hex_36.hex_fd.Thm_QEC_Semantics_Davies_entry_frequencyComponent
import Theorems.hex_4a.hex_2c.Thm_QEC_Semantics_Davies_entry_mul_diagonal
import Theorems.hex_83.hex_0a.Thm_QEC_Semantics_Davies_frequencyComponent_zero
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_d6.hex_5e.Thm_QEC_Semantics_FiniteInstrument_conditionalDensity_toOperator
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_16.hex_f4.Thm_QEC_Semantics_FiniteSubsystem_extendLocalToRegister_one
import Theorems.hex_57.hex_bc.Thm_QEC_Semantics_FiniteSubsystem_extendLocalToRegister_zero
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
import Theorems.hex_7a.hex_76.Thm_QEC_Semantics_finiteLindbladEvolutionLinearMap_zero
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
import Theorems.hex_2c.hex_4a.Thm_QEC_Semantics_traceNorm_neg
attribute [local simp] QEC.Coding.BDL26CSSDaviesLocality.coupling_x
attribute [local simp] QEC.Coding.BDL26CSSDaviesLocality.coupling_y
attribute [local simp] QEC.Coding.BDL26CSSDaviesLocality.coupling_z
attribute [local simp] QEC.Coding.BDL26CSSHamiltonian.check_hermitian
attribute [local simp] QEC.Coding.BDL26CSSHamiltonian.mem_x_checkSupport
attribute [local simp] QEC.Coding.BDL26CSSHamiltonian.mem_z_checkSupport
attribute [local simp] QEC.Coding.BDL26DecodingGraph.correctionRegion_mem
attribute [local simp] QEC.Coding.BDL26DecodingGraph.syndromeRegion_mem
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.alternatingCarrier_zero
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_source_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_target_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_source_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_target_val
attribute [local simp] QEC.Coding.BDL26FiniteTannerSquare.doubleCylinderEndInclusion_apply
attribute [local simp] QEC.Coding.BDL26RXLocalReplacement.xLocalWordPush_single
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzFace_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzQ_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzX_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzZ_card
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.map2Coord_canonicalBasis
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.tannerCoboundary0_canonicalBasis_apply
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.tannerCoboundary1_canonicalBasis_apply
attribute [local simp] QEC.Coding.BDL26RandomPerturbation.centerExpr_eval
attribute [local simp] QEC.Coding.BDL26RandomPerturbation.vertexExpr_eval
attribute [local simp] QEC.Coding.BDL26RandomSeedEmbedding.seedPoint_eq_zero
attribute [local simp] QEC.Coding.BDL26RandomSeedEmbedding.seed_physical_zero
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_bottom
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_diagonal
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_left
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_right
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.foldedSquare_top
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.lower_last_normalized
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.rawFineInteger_interior
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.rawFineInteger_last
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.two_complement_val
attribute [local simp] QEC.Coding.BDL26ReplacementEmbedding.upper_last_normalized
attribute [local simp] QEC.Coding.BDL26ReplacementSupport.fiberPart_apply
attribute [local simp] QEC.Coding.BDL26ReplacementSupport.rxQOutgoing_nonincident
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
attribute [local simp] QEC.Coding.BDL26XLocalConnectingWeight.copiedQ_image_copy
attribute [local simp] QEC.Coding.BDL26XLocalConnectingWeight.copiedQ_image_vertical
attribute [local simp] QEC.Coding.BDL26XLocalConnectingWeight.verticalZ_image_copy
attribute [local simp] QEC.Coding.BDL26XLocalConnectingWeight.verticalZ_image_vertical
attribute [local simp] QEC.Coding.CSSGibbs.badProjector_adjoint
attribute [local simp] QEC.Coding.CSSGibbs.bitOutcome_one
attribute [local simp] QEC.Coding.CSSGibbs.bitOutcome_sign
attribute [local simp] QEC.Coding.CSSGibbs.bitOutcome_zero
attribute [local simp] QEC.Coding.CSSGibbs.hermitian_cssX
attribute [local simp] QEC.Coding.CSSGibbs.hermitian_cssZ
attribute [local simp] QEC.Coding.CSSGibbs.hermitian_row
attribute [local simp] QEC.Coding.CSSGibbs.projector_adjoint
attribute [local simp] QEC.Coding.CSSGibbs.projector_square
attribute [local simp] QEC.Coding.CSSGibbs.realizableEmbedding_apply
attribute [local simp] QEC.Coding.CSSGibbs.row_adjoint
attribute [local simp] QEC.Coding.CSSGibbs.syndromeOutcome_apply
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.ClassicalWeightReduction.boundary_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.linearMapOfBasisImages_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.originalBoundary_single
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.MultiscaleDecoder.RZCoarseGraining.coarseSyndrome_coe
attribute [local simp] QEC.Coding.MultiscaleDecoder.historicalZeroSyndromeInput_supportFitsRadiusTwo
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Coding.PauliSymplectic.jointStabilizerConditionalDensity_toOperator
attribute [local simp] QEC.Coding.PauliSymplectic.jointStabilizerInstrument_kraus
attribute [local simp] QEC.Coding.PauliSymplectic.jointStabilizerInstrument_observe
attribute [local simp] QEC.Coding.PauliSymplectic.stabilizerConditionalDensity_toOperator
attribute [local simp] QEC.Coding.PauliSymplectic.stabilizerInstrument_kraus
attribute [local simp] QEC.Coding.PauliSymplectic.stabilizerInstrument_observe
attribute [local simp] QEC.Coding.PauliSymplectic.toHermitianQubitOperator_apply
attribute [local simp] QEC.Coding.PauliSymplectic.toHermitianQubitOperator_binaryOne
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.advance_of_mem
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.advance_of_notMem
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.mem_closedNeighbors
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.nil_mem_witnessPaths
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.occurrenceHistory_length
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.witnessPartition_zero
attribute [local simp] QEC.Coding.ProbabilisticConstruction.SphericalCap.axialEquiv_fst
attribute [local simp] QEC.Coding.ProbabilisticConstruction.SphericalCap.axialEquiv_snd_apply
attribute [local simp] QEC.Coding.ProbabilisticConstruction.SphericalCap.barycenterMap_apply
attribute [local simp] QEC.Coding.ProbabilisticConstruction.avoid_empty
attribute [local simp] QEC.Coding.ProbabilisticConstruction.avoid_insert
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
attribute [local simp] QEC.Semantics.Davies.entry_diagonal_mul
attribute [local simp] QEC.Semantics.Davies.entry_frequencyComponent
attribute [local simp] QEC.Semantics.Davies.entry_mul_diagonal
attribute [local simp] QEC.Semantics.Davies.frequencyComponent_zero
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.conditionalDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_complementCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocalToRegister_one
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocalToRegister_zero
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
attribute [local simp] QEC.Semantics.finiteLindbladEvolutionLinearMap_zero
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.traceNorm_neg


section
namespace QEC.Coding.BDL26NativePresentationGenerator
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RXLocalReplacement hiding Two
open BDL26QuantitativeBounds BDL26BoundedValence
open BDL26RandomPerturbation
private theorem filterQ_length {A : Type*} (p : A → Query Bool) (as : List A) :
    (filterQ p as).1.length≤ as.length := by
  rw [filterQ_value]
  exact List.length_filter_le _ _
private theorem radius_components (F : Frame) (m : ℕ) :
    F.nx+1≤ radius F m ∧ F.nq+1≤ radius F m ∧ F.nz+1≤ radius F m ∧
    F.nf+1≤ radius F m ∧ F.faces.length+1≤ radius F m ∧ m+1≤ radius F m := by
  simp only [radius,frameSize]
  omega
private theorem pow_mono (R : ℕ) (hR : 1≤ R) {a b : ℕ} (h : a≤ b) : R^a≤ R^b :=
  Nat.pow_le_pow_right hR h
private theorem pow_one_le (R d : ℕ) (hR : 1≤ R) : 1≤ R^d := by
  simpa using pow_mono R hR (show 0≤ d from Nat.zero_le _)
private theorem pow_constant (R d k c : ℕ) (hR : 2≤ R) (hc : c≤2^k) :
    c*R^d≤ R^(d+k) := by
  have hk : c≤ R^k := hc.trans (Nat.pow_le_pow_left hR k)
  calc
    c*R^d ≤ R^k*R^d := Nat.mul_le_mul_right (R^d) hk
    _ = R^(d+k) := by rw [pow_add]; exact Nat.mul_comm _ _
private theorem actual_frame_size (S : OddScale) (n : ℕ) :
    frameSize (generateQ S n).1≤130*Fintype.card (state S n).presentation.Q+1 := by
  let r := generatedRefines S n
  have h := input_labels_le_qubits (state S n).presentation
    (state S n).admissible.toTannerSquareAdmissible (state_boundedValence S n)
  simp only [Triangle,Fintype.card_prod,Two,Fintype.card_fin] at h
  have hc := carrier_counts S n
  unfold frameSize
  rw [r.x_length,r.q_length,r.z_length,r.f_length,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2]
  omega
private theorem actual_qubits_mono (S : OddScale) {i n : ℕ} (hin : i≤ n) :
    Fintype.card (state S i).presentation.Q≤ Fintype.card (state S n).presentation.Q := by
  induction n with
  | zero =>
      have hi : i=0 := by omega
      subst i
      exact Nat.le_refl _
  | succ n ih =>
      by_cases hi : i=n+1
      · subst i; rfl
      · have hi' : i≤ n := by omega
        have hb := nextState_qubit_card_lower S n (state S n)
        change 2*Fintype.card (state S n).presentation.Q≤
          Fintype.card (state S (n+1)).presentation.Q at hb
        exact (ih hi').trans (by omega)
private theorem actual_depth_le (S : OddScale) (n : ℕ) :
    n+1≤ Fintype.card (state S n).presentation.Q := by
  have hp : n+1≤2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; nlinarith
  have hq := state_qubit_card_lower S n
  omega
private theorem inputRadius_lower (S : OddScale) (n : ℕ) :
    8≤ inputRadius S n ∧ n+2≤ inputRadius S n := by
  have hd := actual_depth_le S n
  have he := S.three_le
  unfold inputRadius
  omega
private theorem prefix_radius (S : OddScale) {i n : ℕ} (hin : i≤ n) :
    radius (generateQ S i).1 S.half≤ inputRadius S n := by
  have hf := actual_frame_size S i
  have hq := actual_qubits_mono S hin
  have hs := S.two_half_add_one
  unfold radius inputRadius
  omega
private theorem frameRecords_bound (S : OddScale) (n : ℕ) :
    frameRecords (generateQ S n).1≤15*(130*Fintype.card (state S n).presentation.Q+1) := by
  have hs := actual_frame_size S n
  unfold frameSize frameRecords at *
  omega
private theorem dense_lengths (F : Frame) :
    (denseXQQ F).1.length=F.nx*F.nq ∧ (denseQZQ F).1.length=F.nq*F.nz := by
  simp [denseXQQ,denseQZQ,loopQ_value,flatMapQ_value,mapQ_length,
    rangeQ_value,List.length_flatMap,List.sum_replicate,Nat.mul_comm]
private theorem vertex_length (F : Frame) :
    (vertexCodesQ F).1.length≤ F.nx+F.nq+F.nz := by
  have h := dedupQ_length_le (collectQ [loopQ F.nx (fun x => singletonQ {owner:=x}),
    loopQ F.nq (fun q => singletonQ {family:=1,owner:=q}),
    loopQ F.nz (fun z => singletonQ {family:=2,owner:=z})]).1
  simpa [vertexCodesQ,collectQ,flatMapQ_value,loopQ_value,singletonQ,
    List.length_flatMap,List.sum_replicate,Nat.add_assoc] using h
private theorem edge_length (F : Frame) :
    (edgeCodesQ F).1.length≤ F.nx*F.nq+F.nq*F.nz := by
  have ha := filterQ_length (fun t : ℕ×ℕ×Bool => (t.2.2,2)) (denseXQQ F).1
  have hb := filterQ_length (fun t : ℕ×ℕ×Bool => (t.2.2,2)) (denseQZQ F).1
  have hd := dedupQ_length_le (collectQ [
    mapQ (fun t : ℕ×ℕ×Bool => emitQ {owner:=t.1,p:=t.2.1})
      (filterQ (fun t => (t.2.2,2)) (denseXQQ F).1).1,
    mapQ (fun t : ℕ×ℕ×Bool => emitQ {family:=1,owner:=t.1,p:=t.2.1})
      (filterQ (fun t => (t.2.2,2)) (denseQZQ F).1).1]).1
  rw [(dense_lengths F).1] at ha
  rw [(dense_lengths F).2] at hb
  simp only [edgeCodesQ,collectQ,flatMapQ_value,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_map,mapQ_length,id_eq,List.length_nil] at hd ⊢
  omega
private theorem native_flat_length {A B : Type*} (f : A → Query (List B))
    (xs : List A) (k : ℕ) (hk : ∀a,(f a).1.length=k) :
    (flatMapQ f xs).1.length=xs.length*k := by
  induction xs with
  | nil => simp only [flatMapQ_value,List.flatMap_nil,List.length_nil,Nat.zero_mul]
  | cons a xs ih =>
      change ((f a).1++(flatMapQ f xs).1).length=(xs.length+1)*k
      rw [List.length_append,hk a,ih,Nat.add_mul,Nat.one_mul]
      omega
private theorem native_boundary1_length (vs es : List Code) :
    (cellularBoundary1Q vs es).1.length=vs.length*es.length := by
  let f (e : ℕ) := mapQ (fun v =>
    let ec := es[e]?.getD {}
    let vc := vs[v]?.getD {}
    let hit := edgeVertexTestQ ec vc
    ((v,e,hit.1),2*e+2*v+hit.2+8)) (rangeQ vs.length).1
  change (flatMapQ f (rangeQ es.length).1).1.length=vs.length*es.length
  have hf (e : ℕ) : (f e).1.length=vs.length := by
    exact (mapQ_length _ _).trans (by rw [rangeQ_value,List.length_range])
  rw [native_flat_length f _ _ hf,rangeQ_value,List.length_range,Nat.mul_comm]
private theorem native_boundary2_length (F : Frame) (es : List Code) :
    (cellularBoundary2Q F es).1.length=F.nf*es.length := by
  let f (i : ℕ) :=
    let row := faceAtQ F.faces i
    let cells := mapQ (fun e =>
      let ec := es[e]?.getD {}
      let hit := faceEdgeTestQ row.1 ec
      ((e,i,hit.1),2*e+hit.2+6)) (rangeQ es.length).1
    (cells.1,row.2+cells.2)
  change (flatMapQ f (rangeQ F.nf).1).1.length=F.nf*es.length
  have hf (i : ℕ) : (f i).1.length=es.length := by
    change (mapQ (fun e =>
      let ec := es[e]?.getD {}
      let hit := faceEdgeTestQ (faceAtQ F.faces i).1 ec
      ((e,i,hit.1),2*e+hit.2+6)) (rangeQ es.length).1).1.length=es.length
    rw [mapQ_length,rangeQ_value,List.length_range]
  rw [native_flat_length f _ _ hf,rangeQ_value,List.length_range]
private theorem boundary_lengths (F : Frame) :
    (cellularBoundary1Q (vertexCodesQ F).1 (edgeCodesQ F).1).1.length=
      (vertexCodesQ F).1.length*(edgeCodesQ F).1.length ∧
    (cellularBoundary2Q F (edgeCodesQ F).1).1.length=
      F.nf*(edgeCodesQ F).1.length ∧ (triangleCodesQ F).1.length≤2*F.nf := by
  refine ⟨native_boundary1_length _ _,native_boundary2_length F _,?_⟩
  let f (i : ℕ) := mapQ (fun d => emitQ {family:=3,owner:=i,copy:=d}) [0,1]
  have hf (i : ℕ) : (f i).1.length=2 := by
    exact mapQ_length _ _
  have hl : (loopQ F.nf f).1.length=F.nf*2 := by
    change (flatMapQ f (rangeQ F.nf).1).1.length=F.nf*2
    rw [native_flat_length f _ _ hf,rangeQ_value,List.length_range]
  change (dedupQ (loopQ F.nf f).1).1.length≤2*F.nf
  exact (dedupQ_length_le _).trans_eq (hl.trans (Nat.mul_comm _ _))
private theorem native_setup_outputRecords (S : OddScale) (n : ℕ) :
    outputRecords (setupQ S n).1 =
      let F := (generateQ S n).1
      frameRecords F+4*((denseXQQ F).1.length+(denseQZQ F).1.length+
        (cellularBoundary1Q (vertexCodesQ F).1 (edgeCodesQ F).1).1.length+
        (cellularBoundary2Q F (edgeCodesQ F).1).1.length)+
        11*((vertexCodesQ F).1.length+(edgeCodesQ F).1.length+(triangleCodesQ F).1.length)+
        7*seedRowsQ.1.length+30 := by
  unfold outputRecords setupQ
  rfl
namespace Allocation
end Allocation
attribute [local simp] allocation_appendQ_value
attribute [local simp] allocation_equalCodeQ_value
attribute [local simp] allocation_xqFaceTestQ_value
attribute [local simp] allocation_qzFaceTestQ_value
attribute [local simp] allocation_xqQ_value
attribute [local simp] allocation_qzQ_value
attribute [local simp] allocation_seedFrameQ_value
attribute [local simp] allocation_emitQ_value
attribute [local simp] allocation_singletonQ_value
attribute [local simp] allocation_mapCodesQ_value
attribute [local simp] allocation_facesAtXQ_value
attribute [local simp] allocation_starQsQ_value
attribute [local simp] allocation_starZsQ_value
attribute [local simp] allocation_starSidesQ_value
attribute [local simp] allocation_subVerticesQ_value
attribute [local simp] allocation_subEdgesQ_value
attribute [local simp] allocation_subFacesQ_value
attribute [local simp] allocation_doubleVerticesQ_value
attribute [local simp] allocation_doubleEdgesQ_value
attribute [local simp] allocation_doubleFacesQ_value
attribute [local simp] allocation_qNeighborsQ_value
attribute [local simp] allocation_qDoubleVerticesQ_value
attribute [local simp] allocation_qDoubleEdgesQ_value
attribute [local simp] allocation_rxXCodesQ_value
attribute [local simp] allocation_rxQCodesQ_value
attribute [local simp] allocation_rxZCodesQ_value
attribute [local simp] allocation_gridVertexQ_value
attribute [local simp] allocation_horizontalEdgeQ_value
attribute [local simp] allocation_verticalEdgeQ_value
attribute [local simp] allocation_segmentVertexQ_value
attribute [local simp] allocation_doubleEdgeVertexQ_value
attribute [local simp] allocation_qDoubleEdgeVertexQ_value
attribute [local simp] allocation_qEdgeImageQ_value
attribute [local simp] allocation_bridgeOfVertexQ_value
attribute [local simp] allocation_rxLocalFaceCodesQ_value
attribute [local simp] allocation_rxGlueFaceCodesQ_value
attribute [local simp] allocation_rxOldFaceCodesQ_value
attribute [local simp] allocation_rxFaceCodesQ_value
attribute [local simp] allocation_localFaceEndpointsQ_value
attribute [local simp] allocation_glueFaceEndpointsQ_value
attribute [local simp] allocation_oldFaceEndpointsQ_value
attribute [local simp] allocation_faceEndpointsQ_value
attribute [local simp] allocation_indexFaceQ_value
attribute [local simp] allocation_packFrameQ_value
attribute [local simp] allocation_memCodeQ_value
attribute [local simp] allocation_dedupQ_value
attribute [local simp] allocation_rxFrameQ_value
attribute [local simp] allocation_transposeFrameQ_value
attribute [local simp] allocation_rzFrameQ_value
attribute [local simp] allocation_nextFrameQ_value
attribute [local simp] allocation_historyQ_value
attribute [local simp] allocation_generateQ_value
attribute [local simp] allocation_denseXQQ_value
attribute [local simp] allocation_denseQZQ_value
attribute [local simp] allocation_vertexCodesQ_value
attribute [local simp] allocation_edgeCodesQ_value
attribute [local simp] allocation_edgeVertexTestQ_value
attribute [local simp] allocation_faceEdgeTestQ_value
attribute [local simp] allocation_cellularBoundary1Q_value
attribute [local simp] allocation_cellularBoundary2Q_value
attribute [local simp] allocation_runQ_value
attribute [local simp] allocation_seedRowsQ_value
attribute [local simp] allocation_triangleCodesQ_value
attribute [local simp] allocation_setupQ_value
end QEC.Coding.BDL26NativePresentationGenerator
end

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativePresentationGenerator
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RXLocalReplacement hiding Two
open BDL26QuantitativeBounds BDL26BoundedValence
open BDL26RandomPerturbation
namespace QEC.Coding.BDL26NativePresentationGenerator
theorem _root_.solution (S : OddScale) (n : ℕ) :
    outputRecords (setupQ S n).1≤(inputRadius S n)^10 := by
  let R := inputRadius S n
  let F := (generateQ S n).1
  have hR := (inputRadius_lower S n).1
  have hs := actual_frame_size S n
  have hframe : frameRecords F ≤ 15*(130*Fintype.card (state S n).presentation.Q+1) :=
    frameRecords_bound S n
  have hco := radius_components F 0
  have hr : radius F 0≤ R := by
    have h : radius F S.half ≤ R := prefix_radius S (show n≤ n from le_rfl)
    unfold radius at h ⊢
    omega
  have hx : F.nx≤ R := by omega
  have hq : F.nq≤ R := by omega
  have hz : F.nz≤ R := by omega
  have hf : F.nf≤ R := by omega
  have hv := vertex_length F
  have he := edge_length F
  have hl := boundary_lengths F
  have hd := dense_lengths F
  have hprod : F.nx*F.nq+F.nq*F.nz≤2*R^2 := by nlinarith
  have hprod2 : (vertexCodesQ F).1.length*(edgeCodesQ F).1.length≤6*R^3 := by
    have hv' : (vertexCodesQ F).1.length≤3*R := by omega
    have he' : (edgeCodesQ F).1.length≤2*R^2 := by omega
    have := Nat.mul_le_mul hv' he'
    nlinarith
  have hprod3 : F.nf*(edgeCodesQ F).1.length≤2*R^3 := by
    have := Nat.mul_le_mul hf (he.trans hprod)
    nlinarith
  have hp := pow_constant R 3 7 128 (by omega) (by decide)
  change 128*R^3≤R^10 at hp
  have h1 : R≤ R^3 := by simpa only [pow_one] using pow_mono R (by omega) (by decide : 1≤3)
  have h2 : R^2≤ R^3 := pow_mono R (by omega) (by decide)
  have hpos := pow_one_le R 3 (by omega)
  rw [native_setup_outputRecords]
  change frameRecords F+4*((denseXQQ F).1.length+(denseQZQ F).1.length+
    (cellularBoundary1Q (vertexCodesQ F).1 (edgeCodesQ F).1).1.length+
    (cellularBoundary2Q F (edgeCodesQ F).1).1.length)+
    11*((vertexCodesQ F).1.length+(edgeCodesQ F).1.length+(triangleCodesQ F).1.length)+
    7*seedRowsQ.1.length+30≤ R^10
  rw [hd.1,hd.2,hl.1,hl.2.1,seedRowsQ_length]
  have hQR : 130*Fintype.card (state S n).presentation.Q+1≤R := by
    dsimp only [R,inputRadius]
    omega
  have hframeR := hframe.trans (Nat.mul_le_mul_left 15 hQR)
  have hvertexR : (vertexCodesQ F).1.length≤3*R := by omega
  have hedgeR := he.trans hprod
  have htriR : (triangleCodesQ F).1.length≤2*R := by omega
  have hfour : 4*R≤R^3 := by
    simpa only [pow_one] using pow_constant R 1 2 4 (by omega) (by decide)
  have htwo : 2*R^2≤R^3 := pow_constant R 2 1 2 (by omega) (by decide)
  have hsmall : 8≤R^3 := (show 8≤2^3 by decide).trans
    (Nat.pow_le_pow_left (show 2≤R by omega) 3)
  omega
end QEC.Coding.BDL26NativePresentationGenerator
