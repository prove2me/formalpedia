-- Prove2me | solution 1 for ThreeSum.LightReportingFrontierStep.program_meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T17:59:06.520436+00:00
-- url     : https://prove2.me/submissions/cc875498-04f4-4c34-90c0-3d3c0a6769d4

import Definitions.hex_fd.hex_c6.Def_Submission_ThreeSum_LightReportingPositiveExpand
import Definitions.hex_40.hex_c3.Def_Submission_ThreeSum_ReportingHostPositiveBatch
import Definitions.hex_74.hex_1b.Def_Submission_ThreeSum_LightReportingFrontierStep
import Theorems.hex_c0.hex_4b.Thm_Light_Ends_append
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next
import Theorems.hex_fe.hex_f7.Thm_Light_Ends_pieceThen
import Theorems.hex_84.hex_c5.Thm_Light_Exec_append
import Theorems.hex_f1.hex_a5.Thm_Light_MatAt_congr
import Theorems.hex_12.hex_bc.Thm_Light_Meets_append
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_bb.hex_fa.Thm_Light_SameOn_refl
import Theorems.hex_91.hex_c9.Thm_Light_SameOutside2_refl
import Theorems.hex_79.hex_26.Thm_Light_SameOutside_refl
import Theorems.hex_4a.hex_61.Thm_Light_SegN_getElem
import Theorems.hex_6b.hex_b0.Thm_Light_Seg_congr
import Theorems.hex_b9.hex_99.Thm_Light_frame_append_zeros
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Definitions.hex_40.hex_b4.Def_WeightedCache3SUM_Alias_04c57512725a2a98
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_db.hex_36.Thm_ThreeSumApsp_AbsLe_append
import Theorems.hex_c0.hex_40.Thm_ThreeSumApsp_AbsLe_getElem
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
import Theorems.hex_60.hex_62.Thm_ThreeSum_BlockEncoding_leftSubset_fromSubsets
import Theorems.hex_76.hex_b9.Thm_ThreeSum_BlockEncoding_rightSubset_fromSubsets
import Theorems.hex_63.hex_12.Thm_ThreeSum_BlockEncoding_row_leftSubset
import Theorems.hex_86.hex_7b.Thm_ThreeSum_BlockEncoding_row_outputSubset
import Theorems.hex_d8.hex_f6.Thm_ThreeSum_BlockEncoding_row_rightSubset
import Theorems.hex_63.hex_22.Thm_ThreeSum_BlockIndex_coordEquiv_val
import Theorems.hex_19.hex_c3.Thm_ThreeSum_BlockIndex_indexSet_card
import Theorems.hex_de.hex_2a.Thm_ThreeSum_BlockIndex_indexSet_subset
import Theorems.hex_92.hex_9d.Thm_ThreeSum_BlockIndex_indexSet_union
import Theorems.hex_2e.hex_df.Thm_ThreeSum_BlockIndex_index_unindex
import Theorems.hex_3c.hex_66.Thm_ThreeSum_BlockIndex_mem_indexSet
import Theorems.hex_bf.hex_5f.Thm_ThreeSum_BlockIndex_unindex_index
import Theorems.hex_f0.hex_bc.Thm_ThreeSum_BlockIndexedQuery_prefixIndices_card
import Theorems.hex_ed.hex_ba.Thm_ThreeSum_BlockMaskLayout_packedMasks_length
import Theorems.hex_94.hex_1e.Thm_ThreeSum_BlockMaskLayout_prefixMask_all
import Theorems.hex_ee.hex_51.Thm_ThreeSum_BlockMaskLayout_prefixMask_zero
import Theorems.hex_82.hex_80.Thm_ThreeSum_BlockMaskLayout_rawMasks_length
import Theorems.hex_a6.hex_14.Thm_ThreeSum_BlockRows_flat_row
import Theorems.hex_0e.hex_ff.Thm_ThreeSum_BlockRows_mem_flat
import Theorems.hex_31.hex_17.Thm_ThreeSum_BlockRows_mem_join
import Theorems.hex_f2.hex_7f.Thm_ThreeSum_BlockRows_mem_prefixIndices
import Theorems.hex_cd.hex_ac.Thm_ThreeSum_BlockRows_mem_row
import Theorems.hex_66.hex_a2.Thm_ThreeSum_BlockRows_row_flat
import Theorems.hex_dd.hex_00.Thm_ThreeSum_BlockRows_row_inter
import Theorems.hex_b8.hex_60.Thm_ThreeSum_BlockRows_row_join
import Theorems.hex_8f.hex_b4.Thm_ThreeSum_BlockRows_row_sdiff
import Theorems.hex_13.hex_af.Thm_ThreeSum_BlockRows_row_union
import Theorems.hex_ad.hex_80.Thm_ThreeSum_BoxStages_mem_prefix
import Theorems.hex_b8.hex_6f.Thm_ThreeSum_BoxStages_prefix_all
import Theorems.hex_a1.hex_05.Thm_ThreeSum_BoxStages_prefix_zero
import Theorems.hex_4c.hex_3a.Thm_ThreeSum_BoxStages_stageValue_all
import Theorems.hex_7f.hex_36.Thm_ThreeSum_BoxStages_stageValue_zero
import Theorems.hex_6e.hex_f3.Thm_ThreeSum_ExplicitLayers_leaves_length
import Theorems.hex_44.hex_5d.Thm_ThreeSum_ExplicitLayers_missing_length
import Theorems.hex_35.hex_bc.Thm_ThreeSum_ExplicitLayers_valueSum_zero
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_4f.hex_10.Thm_ThreeSum_LightBlockBoxes_program_meets
import Definitions.hex_4e.hex_b6.Def_WeightedCache3SUM_Alias_427f455cbe093cd3
import Theorems.hex_01.hex_63.Thm_ThreeSum_LightBlockChildren_program_meets
import Theorems.hex_d8.hex_d3.Thm_ThreeSum_LightBlockQuery_program_meets
import Theorems.hex_e5.hex_c9.Thm_ThreeSum_LightBoxStages_program_meets
import Theorems.hex_78.hex_19.Thm_ThreeSum_LightBoxSum_partialSum_length
import Theorems.hex_40.hex_c0.Thm_ThreeSum_LightBoxSum_program_meets
import Theorems.hex_5f.hex_2c.Thm_ThreeSum_LightCanonicalBoxSum_program_meets
import Theorems.hex_99.hex_fa.Thm_ThreeSum_LightDownsetAddress_program_meets
import Theorems.hex_4c.hex_ca.Thm_ThreeSum_LightDownsetSize_program_meets
import Theorems.hex_cf.hex_30.Thm_ThreeSum_LightExplicitSum_program_meets
import Theorems.hex_02.hex_4d.Thm_ThreeSum_LightLeafSum_partialSum_length
import Theorems.hex_2b.hex_31.Thm_ThreeSum_LightLeafSum_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_de.hex_b7.Thm_ThreeSum_LightMaskMinimum_program_meets
import Theorems.hex_43.hex_2a.Thm_ThreeSum_LightMaskUnion_program_meets
import Theorems.hex_fa.hex_3e.Thm_ThreeSum_LightQueryBox_program_meets
import Theorems.hex_93.hex_9d.Thm_ThreeSum_LightQueryEnumeration_program_meets
import Theorems.hex_dd.hex_16.Thm_ThreeSum_LightQueryWeights_program_meets
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Definitions.hex_19.hex_10.Def_WeightedCache3SUM_Alias_a2917ec7b7f9f23f
import Definitions.hex_34.hex_de.Def_WeightedCache3SUM_Alias_fc697fae61d94ff7
import Definitions.hex_c1.hex_c7.Def_WeightedCache3SUM_Alias_bb907f0b533f0452
import Definitions.hex_f3.hex_a9.Def_WeightedCache3SUM_Alias_fb2417efddae0cb5
import Definitions.hex_c0.hex_e7.Def_WeightedCache3SUM_Alias_7f1c96094f5b1c13
import Definitions.hex_10.hex_e4.Def_WeightedCache3SUM_Alias_00b35c3259394183
import Theorems.hex_1e.hex_c1.Thm_ThreeSum_LightReportingFilter_mem_selected
import Theorems.hex_5a.hex_2d.Thm_ThreeSum_LightReportingFilter_program_meets
import Theorems.hex_ef.hex_1b.Thm_ThreeSum_LightReportingFilter_selected_zero
import Definitions.hex_3e.hex_c7.Def_WeightedCache3SUM_Alias_781f7abf8592a079
import Theorems.hex_94.hex_66.Thm_ThreeSum_LightReportingGather_program_meets
import Theorems.hex_30.hex_1a.Thm_ThreeSum_LightReportingPackKeys_program_meets
import Definitions.hex_2d.hex_0e.Def_WeightedCache3SUM_Alias_8a2cd73670b38080
import Definitions.hex_95.hex_b9.Def_WeightedCache3SUM_Alias_bfa505cca5c6af3f
import Definitions.hex_d2.hex_cf.Def_WeightedCache3SUM_Alias_9e2aececf85d8818
import Definitions.hex_98.hex_a1.Def_WeightedCache3SUM_Alias_f4a3749c14d0f5f9
import Definitions.hex_b3.hex_e1.Def_WeightedCache3SUM_Alias_a2387e9e7b890e99
import Definitions.hex_58.hex_92.Def_WeightedCache3SUM_Alias_a02564c7d1f1443e
import Theorems.hex_9d.hex_f2.Thm_ThreeSum_LightReportingSuffixBoxes_program_meets
import Definitions.hex_95.hex_9f.Def_WeightedCache3SUM_Alias_1d08961f6f3268cd
import Definitions.hex_75.hex_47.Def_WeightedCache3SUM_Alias_b15542bf609bcf98
import Theorems.hex_6b.hex_2b.Thm_ThreeSum_LightReportingSuffixLower_scanMask_all
import Theorems.hex_f0.hex_ab.Thm_ThreeSum_LightReportingSuffixLower_scanMask_zero
import Definitions.hex_4d.hex_6a.Def_WeightedCache3SUM_Alias_362a3b2d8940306a
import Definitions.hex_f0.hex_1b.Def_WeightedCache3SUM_Alias_40e937d67ef507b4
import Definitions.hex_9a.hex_d5.Def_WeightedCache3SUM_Alias_dfc7d85d435022ae
import Definitions.hex_29.hex_38.Def_WeightedCache3SUM_Alias_c19df7a51d8d0351
import Theorems.hex_5b.hex_f0.Thm_ThreeSum_LightReportingSuffixSum_partialSum_length
import Theorems.hex_82.hex_8f.Thm_ThreeSum_LightSign_program_meets
import Theorems.hex_ef.hex_6a.Thm_ThreeSum_LightSignedBoxSetup_program_meets
import Theorems.hex_0d.hex_06.Thm_ThreeSum_LightSignedLeafBatch_storedThrough_of_on
import Theorems.hex_38.hex_99.Thm_ThreeSum_LightSignedLeafGeneral_program_meets
import Theorems.hex_de.hex_e3.Thm_ThreeSum_LightSignedLeafTable_program_meets
import Theorems.hex_26.hex_bf.Thm_ThreeSum_LightSignedLeaf_program_meets
import Theorems.hex_12.hex_1e.Thm_ThreeSum_LightSparseQuery_program_meets
import Theorems.hex_08.hex_c4.Thm_ThreeSum_LightStageLookup_program_meets
import Theorems.hex_e6.hex_79.Thm_ThreeSum_LightSubsetEnumerationSetup_program_meets
import Theorems.hex_bf.hex_8a.Thm_ThreeSum_LightSubsetEnumeration_output_length
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Theorems.hex_da.hex_b9.Thm_ThreeSum_LightSubsetSetup_program_meets
import Theorems.hex_ca.hex_bd.Thm_ThreeSum_LightWeightedEnumeration_output_length
import Theorems.hex_94.hex_6d.Thm_ThreeSum_LightWeightedEnumeration_output_zero
import Theorems.hex_b2.hex_27.Thm_ThreeSum_LightWeightedEnumeration_program_meets
import Theorems.hex_d1.hex_dd.Thm_ThreeSum_LightWeightedEnumeration_total_succ
import Theorems.hex_79.hex_35.Thm_ThreeSum_LightWeightedEnumeration_total_zero
import Theorems.hex_bf.hex_60.Thm_ThreeSum_LightZetaCell_program_meets
import Theorems.hex_0f.hex_9f.Thm_ThreeSum_LightZetaPass_program_meets
import Theorems.hex_9c.hex_d3.Thm_ThreeSum_LightZetaStages_program_meets
import Theorems.hex_2c.hex_10.Thm_ThreeSum_MaskDifference_subsetMask_empty
import Theorems.hex_32.hex_b6.Thm_ThreeSum_MaskUnion_scanSet_all
import Theorems.hex_25.hex_a6.Thm_ThreeSum_MaskUnion_scanSet_zero
import Theorems.hex_1a.hex_09.Thm_ThreeSum_OneHotMask_extend_fin
import Theorems.hex_56.hex_8b.Thm_ThreeSum_OneHotMask_mem_natPositions
import Theorems.hex_aa.hex_e4.Thm_ThreeSum_QueryCoordinates_mem_positions
import Theorems.hex_70.hex_14.Thm_ThreeSum_QueryCoordinates_missingSets_length
import Theorems.hex_83.hex_eb.Thm_ThreeSum_QueryCoordinates_positions_length
import Theorems.hex_0c.hex_1a.Thm_ThreeSum_QueryCoordinates_positions_toFinset
import Theorems.hex_ad.hex_f9.Thm_ThreeSum_QueryCoordinates_positions_zero
import Theorems.hex_99.hex_5d.Thm_ThreeSum_QueryCoordinates_selectedPowers_length
import Theorems.hex_61.hex_97.Thm_ThreeSum_QueryCoordinates_selectedPowers_sum
import Theorems.hex_0e.hex_42.Thm_ThreeSum_QueryCoordinates_selectedPowers_zero
import Theorems.hex_f9.hex_88.Thm_ThreeSum_QueryCoordinates_setLayer_length
import Theorems.hex_a9.hex_64.Thm_ThreeSum_QueryCoordinates_total_weights
import Theorems.hex_a1.hex_d3.Thm_ThreeSum_ReportingHostCatalogSelection_selected_box_end
import Theorems.hex_3a.hex_8a.Thm_ThreeSum_ReportingHostMasks_blockSet_card
import Theorems.hex_19.hex_c1.Thm_ThreeSum_ReportingHostMasks_blockSet_mask
import Theorems.hex_d3.hex_e3.Thm_ThreeSum_ReportingHostMasks_blockSet_subset
import Theorems.hex_fb.hex_42.Thm_ThreeSum_ReportingHostMasks_globalChildren_length
import Theorems.hex_9f.hex_98.Thm_ThreeSum_ReportingHostMasks_localChildren_length
import Theorems.hex_bc.hex_6f.Thm_ThreeSum_ReportingHostMasks_localRow_blockSet
import Theorems.hex_de.hex_ff.Thm_ThreeSum_ReportingHostMasks_mem_blockSet
import Theorems.hex_21.hex_a9.Thm_ThreeSum_ReportingHostPackedCatalog_codes_length
import Theorems.hex_82.hex_09.Thm_ThreeSum_ReportingHostPairSegments_leftMasks_length
import Theorems.hex_ad.hex_3d.Thm_ThreeSum_ReportingHostPairSegments_program_meets
import Theorems.hex_b6.hex_6c.Thm_ThreeSum_ReportingHostPairSegments_rightMasks_length
import Theorems.hex_75.hex_c0.Thm_ThreeSum_ReportingHostPositiveBatch_parentAt_eq_get
import Theorems.hex_f3.hex_13.Thm_ThreeSum_ReportingHostPositiveBatch_parentAt_valid
import Theorems.hex_a0.hex_1c.Thm_ThreeSum_ReportingHostPositiveBatch_through_all
import Theorems.hex_44.hex_40.Thm_ThreeSum_ReportingHostPositiveBatch_through_length_le
import Theorems.hex_14.hex_71.Thm_ThreeSum_ReportingHostPositiveBatch_through_succ
import Theorems.hex_15.hex_28.Thm_ThreeSum_ReportingHostPositiveBatch_through_zero
import Theorems.hex_c8.hex_fe.Thm_ThreeSum_ReportingHostQueryBounds_boxStored_of_on
import Theorems.hex_7a.hex_27.Thm_ThreeSum_ReportingHostSuffix_liftSet_card
import Theorems.hex_8f.hex_93.Thm_ThreeSum_ReportingHostSuffix_liftSet_empty
import Theorems.hex_68.hex_3e.Thm_ThreeSum_ReportingHostSuffix_mem_lowerSet
import Theorems.hex_fa.hex_6c.Thm_ThreeSum_ReportingHostSuffix_shiftEmbedding_val
import Theorems.hex_da.hex_56.Thm_ThreeSum_SignedLeaf_mem_explicitMissing
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_7a.hex_3e.Thm_ThreeSum_SubsetAddress_subsetMask_isMask
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_b1.hex_fb.Thm_ThreeSum_SubsetStages_mem_suffix
import Theorems.hex_48.hex_d0.Thm_ThreeSum_SubsetStages_stageValue_all
import Theorems.hex_a5.hex_f5.Thm_ThreeSum_SubsetStages_stageValue_zero
import Theorems.hex_39.hex_0d.Thm_ThreeSum_SubsetStages_suffix_all
import Theorems.hex_2d.hex_8d.Thm_ThreeSum_SubsetStages_suffix_zero
import Theorems.hex_ca.hex_57.Thm_ThreeSum_SubsetTransport_reindex_map
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
attribute [local simp] ThreeSum.BlockEncoding.leftSubset_fromSubsets
attribute [local simp] ThreeSum.BlockEncoding.rightSubset_fromSubsets
attribute [local simp] ThreeSum.BlockEncoding.row_leftSubset
attribute [local simp] ThreeSum.BlockEncoding.row_outputSubset
attribute [local simp] ThreeSum.BlockEncoding.row_rightSubset
attribute [local simp] ThreeSum.BlockIndex.coordEquiv_val
attribute [local simp] ThreeSum.BlockIndex.indexSet_card
attribute [local simp] ThreeSum.BlockIndex.indexSet_subset
attribute [local simp] ThreeSum.BlockIndex.indexSet_union
attribute [local simp] ThreeSum.BlockIndex.index_unindex
attribute [local simp] ThreeSum.BlockIndex.mem_indexSet
attribute [local simp] ThreeSum.BlockIndex.unindex_index
attribute [local simp] ThreeSum.BlockIndexedQuery.prefixIndices_card
attribute [local simp] ThreeSum.BlockMaskLayout.packedMasks_length
attribute [local simp] ThreeSum.BlockMaskLayout.prefixMask_all
attribute [local simp] ThreeSum.BlockMaskLayout.prefixMask_zero
attribute [local simp] ThreeSum.BlockMaskLayout.rawMasks_length
attribute [local simp] ThreeSum.BlockRows.flat_row
attribute [local simp] ThreeSum.BlockRows.mem_flat
attribute [local simp] ThreeSum.BlockRows.mem_join
attribute [local simp] ThreeSum.BlockRows.mem_prefixIndices
attribute [local simp] ThreeSum.BlockRows.mem_row
attribute [local simp] ThreeSum.BlockRows.row_flat
attribute [local simp] ThreeSum.BlockRows.row_inter
attribute [local simp] ThreeSum.BlockRows.row_join
attribute [local simp] ThreeSum.BlockRows.row_sdiff
attribute [local simp] ThreeSum.BlockRows.row_union
attribute [local simp] ThreeSum.BoxStages.mem_prefix
attribute [local simp] ThreeSum.BoxStages.prefix_all
attribute [local simp] ThreeSum.BoxStages.prefix_zero
attribute [local simp] ThreeSum.BoxStages.stageValue_all
attribute [local simp] ThreeSum.BoxStages.stageValue_zero
attribute [local simp] ThreeSum.ExplicitLayers.leaves_length
attribute [local simp] ThreeSum.ExplicitLayers.missing_length
attribute [local simp] ThreeSum.ExplicitLayers.valueSum_zero
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightBoxSum.partialSum_length
attribute [local simp] ThreeSum.LightLeafSum.partialSum_length
attribute [local simp] ThreeSum.LightReportingFilter.mem_selected
attribute [local simp] ThreeSum.LightReportingFilter.selected_zero
attribute [local simp] ThreeSum.LightReportingSuffixLower.scanMask_all
attribute [local simp] ThreeSum.LightReportingSuffixLower.scanMask_zero
attribute [local simp] ThreeSum.LightReportingSuffixSum.partialSum_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_zero
attribute [local simp] ThreeSum.LightWeightedEnumeration.output_length
attribute [local simp] ThreeSum.LightWeightedEnumeration.output_zero
attribute [local simp] ThreeSum.LightWeightedEnumeration.total_succ
attribute [local simp] ThreeSum.LightWeightedEnumeration.total_zero
attribute [local simp] ThreeSum.MaskDifference.subsetMask_empty
attribute [local simp] ThreeSum.MaskUnion.scanSet_all
attribute [local simp] ThreeSum.MaskUnion.scanSet_zero
attribute [local simp] ThreeSum.OneHotMask.extend_fin
attribute [local simp] ThreeSum.OneHotMask.mem_natPositions
attribute [local simp] ThreeSum.QueryCoordinates.mem_positions
attribute [local simp] ThreeSum.QueryCoordinates.missingSets_length
attribute [local simp] ThreeSum.QueryCoordinates.positions_length
attribute [local simp] ThreeSum.QueryCoordinates.positions_toFinset
attribute [local simp] ThreeSum.QueryCoordinates.positions_zero
attribute [local simp] ThreeSum.QueryCoordinates.selectedPowers_length
attribute [local simp] ThreeSum.QueryCoordinates.selectedPowers_sum
attribute [local simp] ThreeSum.QueryCoordinates.selectedPowers_zero
attribute [local simp] ThreeSum.QueryCoordinates.setLayer_length
attribute [local simp] ThreeSum.QueryCoordinates.total_weights
attribute [local simp] ThreeSum.ReportingHostMasks.blockSet_card
attribute [local simp] ThreeSum.ReportingHostMasks.blockSet_mask
attribute [local simp] ThreeSum.ReportingHostMasks.blockSet_subset
attribute [local simp] ThreeSum.ReportingHostMasks.globalChildren_length
attribute [local simp] ThreeSum.ReportingHostMasks.localChildren_length
attribute [local simp] ThreeSum.ReportingHostMasks.localRow_blockSet
attribute [local simp] ThreeSum.ReportingHostMasks.mem_blockSet
attribute [local simp] ThreeSum.ReportingHostPairSegments.leftMasks_length
attribute [local simp] ThreeSum.ReportingHostPairSegments.rightMasks_length
attribute [local simp] ThreeSum.ReportingHostSuffix.liftSet_card
attribute [local simp] ThreeSum.ReportingHostSuffix.liftSet_empty
attribute [local simp] ThreeSum.ReportingHostSuffix.mem_lowerSet
attribute [local simp] ThreeSum.ReportingHostSuffix.shiftEmbedding_val
attribute [local simp] ThreeSum.SignedLeaf.mem_explicitMissing
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.SubsetStages.mem_suffix
attribute [local simp] ThreeSum.SubsetStages.stageValue_all
attribute [local simp] ThreeSum.SubsetStages.stageValue_zero
attribute [local simp] ThreeSum.SubsetStages.suffix_all
attribute [local simp] ThreeSum.SubsetStages.suffix_zero
attribute [local simp] ThreeSum.SubsetTransport.reindex_map
set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingFrontierStep
open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockIndex BlockMaskLayout BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixOrder LightReportingPrefixCatalog LightReportingSuffixCatalog
open ReportingHostMasks LightBlockChildrenIndexed ReportingHostPositive ReportingHostPositiveBatch
open LightReportingPositiveExpand
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace ThreeSum.LightReportingFrontierStep
theorem _root_.solution {μ : ℕ → ℤ}
    {h J k t baseL baseR boxCut boxBase indexBase ptrBase inL inR outL outR masks dstL dstR dst selected maskBase work
      depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ) (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512 * h))))) (hk : k < J) (hp : ∀ pre ∈ pres, ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣ (a w.1 % pMod + lift w.2.1 * pMod + shift) - globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdataL : baseL + (width h J + 1) * downsetCap (width h J) (sourceCut h J) ≤ outL)
    (hdataR : baseR + (width h J + 1) * downsetCap (width h J) (sourceCut h J) ≤ outL)
    (hindex : indexBase + count h (k + 1) ≤ outL) (hptr : ptrBase + count h (k + 1) ≤ outL)
    (hboxesEnd : boxBase + count h (k + 1) * stride (suffixStage J (512 * h) (k + 1)) boxCut ≤ outL)
    (hinL : inL + pres.length ≤ outL) (hinR : inR + pres.length ≤ outL)
    (houtL : outL + pres.length * groupSize h ≤ outR) (houtR : outR + pres.length * groupSize h ≤ masks)
    (hmasks : masks + groupSize h ≤ dstL) (hleft : dstL + groupSize h ≤ dstR) (hright : dstR + groupSize h ≤ dst)
    (hdst : dst + groupSize h ≤ selected) (hselected : selected + groupSize h ≤ maskBase)
    (hqueryMasks : maskBase + LightSparseQuery.queryItems (residualSize h J (k + 1)) t ≤ work)
    (hspace : work + 1 + tableSize (width h J) + (width h J + 1) ≤ lim.space)
    (hpowSpace : work + (2 * width h J + 2) ≤ lim.space)
    (hemodSpace :
      work + (Nat.log 2 (LightReportingCatalogLookup.valueBound (width h J) (count h (k + 1)) + 1) + 2) ≤ lim.space)
    (hword : (((width h J + 1) * 2 ^ (width h J + 1) : ℕ) : ℤ) ≤ lim.word)
    (hlookupWord : (LightReportingCatalogLookup.word (width h J) (count h (k + 1)) : ℤ) ≤ lim.word)
    (hvalueWord :
      (LightSparseQuery.magnitudeBound (suffixStage J (512 * h) (k + 1)) (suffixStage J (512 * h) (k + 1))
            (residualSize h J (k + 1)) t B.card C.card :
          ℤ) ≤
        lim.word)
    (ht : t ≤ residualSize h J (k + 1) + 1) (hboxCut : boxCut ≤ residualSize h J (k + 1))
    (hflags : residualSize h J (k + 1) - t ≤ boxCut)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J) (leftSource pMod B b w.2.2) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J) (rightSource pMod shift C c w.2.2) (width h J))
    (hindexData :
      ∃ S : List ℤ,
        Seg μ indexBase S ∧
          S.Perm
              (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J (k + 1)) (count h (k + 1))) ∧
            S.Pairwise (· ≤ ·))
    (hptrs :
      SegN μ ptrBase
        (List.ofFn fun i : Fin (count h (k + 1)) => boxBase + i.val * stride (suffixStage J (512 * h) (k + 1)) boxCut))
    (hboxes :
      ∀ i < count h (k + 1),
        LightBoxStages.StoredThrough μ (boxBase + i * stride (suffixStage J (512 * h) (k + 1)) boxCut) boxCut
          (leafWeight (block_fit (Nat.succ_le_of_lt hk)) (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
            (suffixStage J (512 * h) (k + 1)) (preL h J (k + 1) i) (preR h J (k + 1) i))
          (suffixStage J (512 * h) (k + 1)))
    (hparentsL : SegN μ inL (pres.map fun pre => subsetMask (leftPrefix k (prefixRows (J := J) pre))))
    (hparentsR :
      SegN μ inR (pres.map fun pre => subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre))))
    (hd : depth + 2 * width h J + 17 ≤ lim.depth) :
    Meets lim program 50 depth
      [width h J, h, rowMask (outputRows w.2.2) ⟨k, hk⟩, subsetMask (querySet k (outputRows w.2.2)), masks, dstL, dstR,
        work, sourceCut h J, suffixStage J (512 * h) (k + 1), (k + 1) * h, residualSize h J (k + 1), t, baseL, baseR,
        boxCut, indexBase, ptrBase, count h (k + 1), groupSize h, dst, selected, maskBase, (k + 1) * (512 * h), inL,
        inR, pres.length, outL, outR]
      μ (time h J k t pres.length)
      (fun r ν =>
        let next := pres.flatMap (fun pre => positiveChildren (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w pre hk)
        r = (next.length : ℤ) ∧
          SegN ν outL (next.map fun pre => subsetMask (leftPrefix (k + 1) (prefixRows (J := J) pre))) ∧
            SegN ν outR
                (next.map fun pre => subsetMask (rightPrefix (k + 1) (outputRows w.2.2) (prefixRows (J := J) pre))) ∧
              KeptOutputs μ ν masks outL outR next.length) :=
  by
  let I := rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c
  obtain ⟨S, hseg, hperm, hsorted⟩ := hindexData
  have hlenS := hperm.length_eq.trans (ReportingHostPackedCatalog.codes_length _ _)
  have hGpos : 0 < groupSize h := Nat.choose_pos (by omega)
  have hNspace : pres.length ≤ lim.space := (Nat.le_mul_of_pos_right _ hGpos).trans (by omega)
  have hmask (U : Finset (Fin (width h J))) : (subsetMask U : ℤ) ≤ lim.word :=
    by
    have hpow : (2 ^ (width h J) : ℕ) ≤ (width h J + 1) * 2 ^ (width h J + 1) :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact (Int.ofNat_le.mpr ((subsetMask_isMask U).1.le.trans hpow)).trans hword
  apply Meets.of_body (p := 50) (by rfl : program[50]? = some (body 49))
  unfold body time
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, LightReportingPositiveExpand.time]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [LightReportingPositiveExpand.time] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightReportingPositiveExpand.time] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  refine
    Ends.pieceThen
      (Ends.for (lim := lim) (P := program) (d := depth) (i := 30) (hi := v 26) (body := roundBody 49) (T :=
        pres.length * (LightReportingPositiveExpand.time h J k t + 180) + 30) (Q :=
        Inv μ I w pres hk t baseL baseR boxCut indexBase ptrBase inL inR outL outR masks dstL dstR dst selected maskBase
          work pres.length)
        (Inv μ I w pres hk t baseL baseR boxCut indexBase ptrBase inL inR outL outR masks dstL dstR dst selected
          maskBase work)
        pres.length (LightReportingPositiveExpand.time h J k t + 160) ?start ?round ?done ?bound (hT := by
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [] <;> first
              | omega
              | (ring_nf; omega))))
      ?after
  case start =>
    refine ⟨0, 0, 0, μ, ?_, ?_, ?_, SameOn.refl⟩
    · simp [update_frame_setLocal, through_zero]
      exact (frame_append_zeros _ 3).symm
    · simp [through_zero, SegN]
    · simp [through_zero, SegN]
  case round =>
    rintro j _ hj _ ⟨left, right, ret, ν, rfl, houtLeft, houtRight, hkeep⟩
    have hlen := through_length_le (j := j) I w pres hk
    have hmul := Nat.mul_le_mul_right (groupSize h) (show j + 1 ≤ pres.length by omega)
    have hcap : (through I w pres hk j).length + groupSize h ≤ pres.length * groupSize h :=
      by
      simp only [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hGcap : groupSize h ≤ pres.length * groupSize h := Nat.le_mul_of_pos_left _ (by omega)
    have hreadBelow (i : ℕ) (hi : i < outL) : ν i = μ i := hkeep i ⟨by omega, Or.inl hi, Or.inl (by omega)⟩
    have hreadL : ν (inL + j) = (subsetMask (leftPrefix k (prefixRows (J := J) (parentAt pres j))) : ℤ) :=
      by
      rw [hreadBelow _ (by omega), parentAt_eq_get pres hj]
      have hh := hparentsL.getElem (i := j) (by simpa only [List.length_map] using hj)
      simpa only [List.getElem_map] using hh
    have hreadR :
      ν (inR + j) = (subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (parentAt pres j))) : ℤ) :=
      by
      rw [hreadBelow _ (by omega), parentAt_eq_get pres hj]
      have hh := hparentsR.getElem (i := j) (by simpa only [List.length_map] using hj)
      simpa only [List.getElem_map] using hh
    have hlword := hmask (leftPrefix k (prefixRows (J := J) (parentAt pres j)))
    have hrword := hmask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (parentAt pres j)))
    have hsourceL :=
      LightSignedLeafBatch.storedThrough_of_on hstoredL (by intro i _ hi; exact hreadBelow i (hi.trans_le hdataL))
    have hsourceR :=
      LightSignedLeafBatch.storedThrough_of_on hstoredR (by intro i _ hi; exact hreadBelow i (hi.trans_le hdataR))
    have hindexData' :
      ∃ S : List ℤ,
        Seg ν indexBase S ∧
          S.Perm
              (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J (k + 1)) (count h (k + 1))) ∧
            S.Pairwise (· ≤ ·) :=
      by
      refine ⟨S, ?_, hperm, hsorted⟩
      intro i hi
      exact (hreadBelow _ (by rw [hlenS] at hi; omega)).trans (hseg i hi)
    have hptrs' :
      SegN ν ptrBase
        (List.ofFn fun i : Fin (count h (k + 1)) =>
          boxBase + i.val * stride (suffixStage J (512 * h) (k + 1)) boxCut) :=
      by
      intro i hi
      have hi' : i < count h (k + 1) := by simpa only [List.length_map, List.length_ofFn] using hi
      exact (hreadBelow _ (by omega)).trans (hptrs i hi)
    have hboxes' (i : ℕ) (hi : i < count h (k + 1)) :=
      ReportingHostQueryBounds.boxStored_of_on (hboxes i hi)
        (by
          intro u _ hu
          exact hreadBelow u (hu.trans_le (ReportingHostCatalogSelection.selected_box_end hi hboxesEnd)))
    unfold roundBody
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine
        _root_.Light.Ends.setToThen (subsetMask (leftPrefix k (prefixRows (J := J) (parentAt pres j))) : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hreadL,
              LightReportingPositiveExpand.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [hreadL, LightReportingPositiveExpand.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hreadL, LightReportingPositiveExpand.time] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine
        _root_.Light.Ends.setToThen
          (subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (parentAt pres j))) : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hreadR,
              LightReportingPositiveExpand.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [hreadR, LightReportingPositiveExpand.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hreadR, LightReportingPositiveExpand.time] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    have he :=
      (LightReportingPositiveExpand.program_meets (depth := depth + 1) (μ := ν) (k := k) (outL :=
            outL + (through I w pres hk j).length) (outR := outR + (through I w pres hk j).length) pMod shift A B C a b
            c w (parentAt pres j) hk (parentAt_valid w.2.2 pres hp hj) hkey hw (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hmasks hleft hright hdst hselected hqueryMasks hspace hpowSpace
            hemodSpace hword hlookupWord hvalueWord ht hboxCut hflags hsourceL hsourceR hindexData' hptrs' hboxes'
            (by omega)).append
        [body 49]
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      first
      | refine _root_.Light.Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
      | refine _root_.Light.Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil,
              LightReportingPositiveExpand.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [LightReportingPositiveExpand.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 => omega
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightReportingPositiveExpand.time] <;> omega)
      on_goal -1 =>
        (rintro found ν₂ ⟨hfound, hnewLeft, hnewRight, hkeepNew⟩;
          try with_unfolding_none refine _root_.Light.Ends.skip ?_)
    change found = ((positiveChildren I w (parentAt pres j) hk).length : ℤ) at hfound
    change
      KeptOutputs ν ν₂ masks (outL + (through I w pres hk j).length) (outR + (through I w pres hk j).length)
        (positiveChildren I w (parentAt pres j) hk).length at hkeepNew
    have hstep := through_succ I w pres hk hj
    have hnextLen :
      (through I w pres hk (j + 1)).length =
        (through I w pres hk j).length + (positiveChildren I w (parentAt pres j) hk).length :=
      by rw [hstep, List.length_append]
    have hnextCap : (through I w pres hk (j + 1)).length ≤ pres.length * groupSize h :=
      (through_length_le I w pres hk).trans hmul
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen ((through I w pres hk (j + 1)).length : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hfound, hnextLen,
              LightReportingPositiveExpand.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [hfound, hnextLen, LightReportingPositiveExpand.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hfound, hnextLen,
              LightReportingPositiveExpand.time] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    refine
      ⟨by simp, (subsetMask (leftPrefix k (prefixRows (J := J) (parentAt pres j))) : ℤ),
        (subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) (parentAt pres j))) : ℤ), found, ν₂, ?_, ?_,
        ?_, ?_⟩
    · simp [update_frame_setLocal]
    · change
        Seg ν₂ outL
          (((through I w pres hk (j + 1)).map fun pre => subsetMask (leftPrefix (k + 1) (prefixRows (J := J) pre))).map
            fun x : ℕ => (x : ℤ))
      rw [hstep, List.map_append, List.map_append, seg_append]
      refine ⟨?_, ?_⟩
      · apply houtLeft.congr
        intro i hi
        have hi' : i < (through I w pres hk j).length := by simpa only [List.length_map] using hi
        exact hkeepNew _ ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
      · simpa only [List.length_map] using hnewLeft
    · change
        Seg ν₂ outR
          (((through I w pres hk (j + 1)).map fun pre =>
                subsetMask (rightPrefix (k + 1) (outputRows w.2.2) (prefixRows (J := J) pre))).map
            fun x : ℕ => (x : ℤ))
      rw [hstep, List.map_append, List.map_append, seg_append]
      refine ⟨?_, ?_⟩
      · apply houtRight.congr
        intro i hi
        have hi' : i < (through I w pres hk j).length := by simpa only [List.length_map] using hi
        exact hkeepNew _ ⟨by omega, Or.inr (by omega), Or.inl (by omega)⟩
      · simpa only [List.length_map] using hnewRight
    · intro i hi
      rw [hnextLen] at hi
      apply (hkeepNew i ⟨hi.1, ?_, ?_⟩).trans
      · exact hkeep i ⟨hi.1, by rcases hi.2.1 with h | h <;> omega, by rcases hi.2.2 with h | h <;> omega⟩
      · rcases hi.2.1 with h | h <;> omega
      · rcases hi.2.2 with h | h <;> omega
  case done =>
    intro σ _ hs
    exact hs
  case bound =>
    rintro j _ hj _ ⟨left, right, ret, ν, rfl, _, _, _⟩
    ( (try have := _root_.Light.Std.space_le (by assumption))
      (try have := _root_.Light.Std.const_le (by assumption))
      simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
  case after =>
    rintro _ ⟨left, right, ret, ν, rfl, houtLeft, houtRight, hkeep⟩
    have hlen := through_length_le (j := pres.length) I w pres hk
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen ((through I w pres hk pres.length).length : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil,
              LightReportingPositiveExpand.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [LightReportingPositiveExpand.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightReportingPositiveExpand.time] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    have he := through_all I w pres hk
    refine ⟨by simp [he, I], ?_, ?_, ?_⟩
    · simpa only [he] using houtLeft
    · simpa only [he] using houtRight
    · simpa only [he] using hkeep
end ThreeSum.LightReportingFrontierStep
