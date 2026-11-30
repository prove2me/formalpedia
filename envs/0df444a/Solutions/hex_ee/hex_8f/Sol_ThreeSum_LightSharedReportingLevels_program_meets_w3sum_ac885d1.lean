-- Prove2me | solution 1 for ThreeSum.LightSharedReportingLevels.program_meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T18:41:15.076001+00:00
-- url     : https://prove2.me/submissions/31b8d4e0-550a-4c52-b165-2be90dbaf9da

import Definitions.hex_a4.hex_60.Def_Submission_ThreeSum_LightSharedReportingCell
import Definitions.hex_4e.hex_5d.Def_Submission_ThreeSum_SharedReportingBankLevels
import Definitions.hex_e7.hex_1c.Def_Submission_ThreeSum_LightSharedReportingLoop
import Definitions.hex_5a.hex_c3.Def_Submission_ThreeSum_LightSharedReportingLevels
import Theorems.hex_c0.hex_4b.Thm_Light_Ends_append
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next
import Theorems.hex_fe.hex_f7.Thm_Light_Ends_pieceThen
import Theorems.hex_84.hex_c5.Thm_Light_Exec_append
import Theorems.hex_12.hex_bc.Thm_Light_Meets_append
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_bb.hex_fa.Thm_Light_SameOn_refl
import Theorems.hex_91.hex_c9.Thm_Light_SameOutside2_refl
import Theorems.hex_79.hex_26.Thm_Light_SameOutside_refl
import Theorems.hex_b9.hex_99.Thm_Light_frame_append_zeros
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_db.hex_36.Thm_ThreeSumApsp_AbsLe_append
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
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_4f.hex_10.Thm_ThreeSum_LightBlockBoxes_program_meets
import Definitions.hex_4e.hex_b6.Def_WeightedCache3SUM_Alias_427f455cbe093cd3
import Definitions.hex_04.hex_c0.Def_WeightedCache3SUM_Alias_ced581dbf41e1ce0
import Theorems.hex_01.hex_63.Thm_ThreeSum_LightBlockChildren_program_meets
import Theorems.hex_79.hex_e0.Thm_ThreeSum_LightBlockQuery_meets
import Theorems.hex_d8.hex_d3.Thm_ThreeSum_LightBlockQuery_program_meets
import Definitions.hex_85.hex_7b.Def_WeightedCache3SUM_Alias_180c3abfd6d390ad
import Theorems.hex_e5.hex_c9.Thm_ThreeSum_LightBoxStages_program_meets
import Definitions.hex_65.hex_ff.Def_WeightedCache3SUM_Alias_443601c744eb157d
import Theorems.hex_78.hex_19.Thm_ThreeSum_LightBoxSum_partialSum_length
import Theorems.hex_40.hex_c0.Thm_ThreeSum_LightBoxSum_program_meets
import Definitions.hex_69.hex_b5.Def_WeightedCache3SUM_Alias_84a6d1c69132a490
import Theorems.hex_5f.hex_2c.Thm_ThreeSum_LightCanonicalBoxSum_program_meets
import Definitions.hex_58.hex_2c.Def_WeightedCache3SUM_Alias_673095557addf664
import Theorems.hex_99.hex_fa.Thm_ThreeSum_LightDownsetAddress_program_meets
import Definitions.hex_2f.hex_7a.Def_WeightedCache3SUM_Alias_31257a44f822c74e
import Theorems.hex_4c.hex_ca.Thm_ThreeSum_LightDownsetSize_program_meets
import Theorems.hex_b6.hex_4f.Thm_ThreeSum_LightExplicitSum_meets
import Theorems.hex_cf.hex_30.Thm_ThreeSum_LightExplicitSum_program_meets
import Theorems.hex_cf.hex_73.Thm_ThreeSum_LightLeafSum_meets
import Theorems.hex_02.hex_4d.Thm_ThreeSum_LightLeafSum_partialSum_length
import Theorems.hex_2b.hex_31.Thm_ThreeSum_LightLeafSum_program_meets
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Definitions.hex_d3.hex_ef.Def_WeightedCache3SUM_Alias_2ab790e73b946b9f
import Theorems.hex_de.hex_b7.Thm_ThreeSum_LightMaskMinimum_program_meets
import Definitions.hex_f8.hex_16.Def_WeightedCache3SUM_Alias_c287aeb916bf4368
import Theorems.hex_43.hex_2a.Thm_ThreeSum_LightMaskUnion_program_meets
import Definitions.hex_8f.hex_82.Def_WeightedCache3SUM_Alias_e3ff37f6db941441
import Theorems.hex_fa.hex_3e.Thm_ThreeSum_LightQueryBox_program_meets
import Definitions.hex_94.hex_c8.Def_WeightedCache3SUM_Alias_daea56ef26e5693b
import Theorems.hex_93.hex_9d.Thm_ThreeSum_LightQueryEnumeration_program_meets
import Definitions.hex_b4.hex_e1.Def_WeightedCache3SUM_Alias_874c626a95c648fa
import Theorems.hex_dd.hex_16.Thm_ThreeSum_LightQueryWeights_program_meets
import Definitions.hex_5a.hex_92.Def_WeightedCache3SUM_Alias_4b4040d8de1fb856
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Definitions.hex_f1.hex_66.Def_WeightedCache3SUM_Alias_32e47c9a32bb047b
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_0f.hex_33.Thm_ThreeSum_LightReportingAffine_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Definitions.hex_19.hex_10.Def_WeightedCache3SUM_Alias_a2917ec7b7f9f23f
import Definitions.hex_34.hex_de.Def_WeightedCache3SUM_Alias_fc697fae61d94ff7
import Definitions.hex_c1.hex_c7.Def_WeightedCache3SUM_Alias_bb907f0b533f0452
import Definitions.hex_f3.hex_a9.Def_WeightedCache3SUM_Alias_fb2417efddae0cb5
import Definitions.hex_c0.hex_e7.Def_WeightedCache3SUM_Alias_7f1c96094f5b1c13
import Definitions.hex_10.hex_e4.Def_WeightedCache3SUM_Alias_00b35c3259394183
import Definitions.hex_57.hex_69.Def_WeightedCache3SUM_Alias_62113581f113eb47
import Theorems.hex_1e.hex_c1.Thm_ThreeSum_LightReportingFilter_mem_selected
import Theorems.hex_5a.hex_2d.Thm_ThreeSum_LightReportingFilter_program_meets
import Theorems.hex_ef.hex_1b.Thm_ThreeSum_LightReportingFilter_selected_zero
import Definitions.hex_a2.hex_2e.Def_WeightedCache3SUM_Alias_0d2857ef7f97fcc6
import Definitions.hex_3e.hex_c7.Def_WeightedCache3SUM_Alias_781f7abf8592a079
import Theorems.hex_81.hex_26.Thm_ThreeSum_LightReportingGather_meets
import Theorems.hex_94.hex_66.Thm_ThreeSum_LightReportingGather_program_meets
import Definitions.hex_18.hex_3d.Def_WeightedCache3SUM_Alias_166ac700a68b6c71
import Theorems.hex_30.hex_1a.Thm_ThreeSum_LightReportingPackKeys_program_meets
import Definitions.hex_2d.hex_0e.Def_WeightedCache3SUM_Alias_8a2cd73670b38080
import Definitions.hex_95.hex_b9.Def_WeightedCache3SUM_Alias_bfa505cca5c6af3f
import Definitions.hex_d2.hex_cf.Def_WeightedCache3SUM_Alias_9e2aececf85d8818
import Definitions.hex_98.hex_a1.Def_WeightedCache3SUM_Alias_f4a3749c14d0f5f9
import Definitions.hex_b3.hex_e1.Def_WeightedCache3SUM_Alias_a2387e9e7b890e99
import Definitions.hex_58.hex_92.Def_WeightedCache3SUM_Alias_a02564c7d1f1443e
import Definitions.hex_1d.hex_a5.Def_WeightedCache3SUM_Alias_7aba91d69ad782cd
import Theorems.hex_9d.hex_f2.Thm_ThreeSum_LightReportingSuffixBoxes_program_meets
import Definitions.hex_95.hex_9f.Def_WeightedCache3SUM_Alias_1d08961f6f3268cd
import Definitions.hex_75.hex_47.Def_WeightedCache3SUM_Alias_b15542bf609bcf98
import Definitions.hex_cf.hex_ee.Def_WeightedCache3SUM_Alias_4b224c9ee30c137c
import Definitions.hex_6c.hex_3b.Def_WeightedCache3SUM_Alias_19b3e85e5c649202
import Definitions.hex_09.hex_9d.Def_WeightedCache3SUM_Alias_16a1ef9ca6dc708f
import Theorems.hex_6b.hex_2b.Thm_ThreeSum_LightReportingSuffixLower_scanMask_all
import Theorems.hex_f0.hex_ab.Thm_ThreeSum_LightReportingSuffixLower_scanMask_zero
import Definitions.hex_4d.hex_6a.Def_WeightedCache3SUM_Alias_362a3b2d8940306a
import Definitions.hex_f0.hex_1b.Def_WeightedCache3SUM_Alias_40e937d67ef507b4
import Definitions.hex_9a.hex_d5.Def_WeightedCache3SUM_Alias_dfc7d85d435022ae
import Definitions.hex_29.hex_38.Def_WeightedCache3SUM_Alias_c19df7a51d8d0351
import Definitions.hex_7e.hex_a8.Def_WeightedCache3SUM_Alias_1c576168946d3ece
import Theorems.hex_5b.hex_f0.Thm_ThreeSum_LightReportingSuffixSum_partialSum_length
import Definitions.hex_cc.hex_8b.Def_WeightedCache3SUM_Alias_dc0a334da481a327
import Definitions.hex_1e.hex_72.Def_WeightedCache3SUM_Alias_9ec307913a0c2e1a
import Definitions.hex_16.hex_56.Def_WeightedCache3SUM_Alias_70e2e63cbf342643
import Definitions.hex_4c.hex_fe.Def_WeightedCache3SUM_Alias_fe8c98caddea3b8f
import Definitions.hex_57.hex_74.Def_WeightedCache3SUM_Alias_3cbba57b9f47c556
import Theorems.hex_82.hex_8f.Thm_ThreeSum_LightSign_program_meets
import Theorems.hex_40.hex_b3.Thm_ThreeSum_LightSignedBoxSetup_meets
import Theorems.hex_ef.hex_6a.Thm_ThreeSum_LightSignedBoxSetup_program_meets
import Theorems.hex_a9.hex_1e.Thm_ThreeSum_LightSignedLeafBatch_meets
import Theorems.hex_0d.hex_06.Thm_ThreeSum_LightSignedLeafBatch_storedThrough_of_on
import Theorems.hex_18.hex_8e.Thm_ThreeSum_LightSignedLeafCell_meets
import Definitions.hex_4f.hex_b1.Def_WeightedCache3SUM_Alias_d9b8d9638683d951
import Theorems.hex_38.hex_99.Thm_ThreeSum_LightSignedLeafGeneral_program_meets
import Theorems.hex_6c.hex_e2.Thm_ThreeSum_LightSignedLeafTable_meets
import Theorems.hex_de.hex_e3.Thm_ThreeSum_LightSignedLeafTable_program_meets
import Theorems.hex_34.hex_b0.Thm_ThreeSum_LightSignedLeaf_meets
import Theorems.hex_26.hex_bf.Thm_ThreeSum_LightSignedLeaf_program_meets
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Theorems.hex_7f.hex_c0.Thm_ThreeSum_LightSmallDivide_program_meets
import Theorems.hex_34.hex_a6.Thm_ThreeSum_LightSparseQuery_meets
import Theorems.hex_12.hex_1e.Thm_ThreeSum_LightSparseQuery_program_meets
import Definitions.hex_97.hex_d7.Def_WeightedCache3SUM_Alias_5c1e55e66cf081b7
import Theorems.hex_08.hex_c4.Thm_ThreeSum_LightStageLookup_program_meets
import Definitions.hex_77.hex_af.Def_WeightedCache3SUM_Alias_f29d07b5f5ce2e2c
import Theorems.hex_e6.hex_79.Thm_ThreeSum_LightSubsetEnumerationSetup_program_meets
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_bf.hex_8a.Thm_ThreeSum_LightSubsetEnumeration_output_length
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Definitions.hex_30.hex_5c.Def_WeightedCache3SUM_Alias_037fdff845f4735d
import Definitions.hex_ed.hex_55.Def_WeightedCache3SUM_Alias_8a94481881de516b
import Theorems.hex_da.hex_b9.Thm_ThreeSum_LightSubsetSetup_program_meets
import Theorems.hex_d0.hex_bd.Thm_ThreeSum_LightSwitchDepth_meets
import Theorems.hex_81.hex_93.Thm_ThreeSum_LightSwitchDepth_program_meets
import Theorems.hex_6a.hex_ec.Thm_ThreeSum_LightSwitch_meets
import Theorems.hex_48.hex_87.Thm_ThreeSum_LightSwitch_program_meets
import Definitions.hex_d5.hex_84.Def_WeightedCache3SUM_Alias_faf0bf412734022a
import Theorems.hex_ca.hex_bd.Thm_ThreeSum_LightWeightedEnumeration_output_length
import Theorems.hex_94.hex_6d.Thm_ThreeSum_LightWeightedEnumeration_output_zero
import Theorems.hex_b2.hex_27.Thm_ThreeSum_LightWeightedEnumeration_program_meets
import Theorems.hex_d1.hex_dd.Thm_ThreeSum_LightWeightedEnumeration_total_succ
import Theorems.hex_79.hex_35.Thm_ThreeSum_LightWeightedEnumeration_total_zero
import Definitions.hex_bb.hex_02.Def_WeightedCache3SUM_Alias_c0e528b1e0cee255
import Definitions.hex_78.hex_e7.Def_WeightedCache3SUM_Alias_44f02ed11cdb23f7
import Theorems.hex_bf.hex_60.Thm_ThreeSum_LightZetaCell_program_meets
import Definitions.hex_0e.hex_34.Def_WeightedCache3SUM_Alias_d110f06b53aa1a96
import Theorems.hex_0f.hex_9f.Thm_ThreeSum_LightZetaPass_program_meets
import Definitions.hex_68.hex_69.Def_WeightedCache3SUM_Alias_197272b1cee37ac5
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
import Theorems.hex_3a.hex_8a.Thm_ThreeSum_ReportingHostMasks_blockSet_card
import Theorems.hex_19.hex_c1.Thm_ThreeSum_ReportingHostMasks_blockSet_mask
import Theorems.hex_d3.hex_e3.Thm_ThreeSum_ReportingHostMasks_blockSet_subset
import Theorems.hex_fb.hex_42.Thm_ThreeSum_ReportingHostMasks_globalChildren_length
import Theorems.hex_9f.hex_98.Thm_ThreeSum_ReportingHostMasks_localChildren_length
import Theorems.hex_bc.hex_6f.Thm_ThreeSum_ReportingHostMasks_localRow_blockSet
import Theorems.hex_de.hex_ff.Thm_ThreeSum_ReportingHostMasks_mem_blockSet
import Theorems.hex_82.hex_09.Thm_ThreeSum_ReportingHostPairSegments_leftMasks_length
import Theorems.hex_ad.hex_3d.Thm_ThreeSum_ReportingHostPairSegments_program_meets
import Theorems.hex_b6.hex_6c.Thm_ThreeSum_ReportingHostPairSegments_rightMasks_length
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets
import Theorems.hex_7a.hex_27.Thm_ThreeSum_ReportingHostSuffix_liftSet_card
import Theorems.hex_8f.hex_93.Thm_ThreeSum_ReportingHostSuffix_liftSet_empty
import Theorems.hex_68.hex_3e.Thm_ThreeSum_ReportingHostSuffix_mem_lowerSet
import Theorems.hex_fa.hex_6c.Thm_ThreeSum_ReportingHostSuffix_shiftEmbedding_val
import Theorems.hex_bb.hex_f8.Thm_ThreeSum_SharedReportingBankLayout_pair_scratch
import Theorems.hex_0c.hex_b2.Thm_ThreeSum_SharedReportingBankLayout_table_scratch
import Theorems.hex_cc.hex_64.Thm_ThreeSum_SharedReportingBankLevels_Built_append
import Theorems.hex_00.hex_5c.Thm_ThreeSum_SharedReportingBankLevels_Built_empty
import Theorems.hex_27.hex_53.Thm_ThreeSum_SharedReportingBankLevels_baseAt_mono
import Theorems.hex_c9.hex_d8.Thm_ThreeSum_SharedReportingBankLevels_baseAt_zero
import Theorems.hex_6b.hex_4f.Thm_ThreeSum_SharedReportingBankLevels_boxCut_le
import Definitions.hex_25.hex_6d.Def_WeightedCache3SUM_Alias_4ca9f0cf2a6baf04
import Theorems.hex_aa.hex_cf.Thm_ThreeSum_SharedReportingBankLevels_count_mono
import Theorems.hex_f5.hex_bd.Thm_ThreeSum_SharedReportingBankLevels_count_succ
import Theorems.hex_d5.hex_6a.Thm_ThreeSum_SharedReportingBankLevels_count_zero
import Theorems.hex_45.hex_b3.Thm_ThreeSum_SharedReportingBankLevels_finish_baseAt
import Theorems.hex_a2.hex_f2.Thm_ThreeSum_SharedReportingBankLevels_level_le
import Theorems.hex_18.hex_ed.Thm_ThreeSum_SharedReportingBankLevels_pre_cut
import Theorems.hex_ab.hex_ee.Thm_ThreeSum_SharedReportingBankLevels_residual_le_width
import Theorems.hex_85.hex_03.Thm_ThreeSum_SharedReportingBankLevels_span_mono
import Theorems.hex_96.hex_1b.Thm_ThreeSum_SharedReportingBankLevels_span_succ
import Theorems.hex_ae.hex_ec.Thm_ThreeSum_SharedReportingBankLevels_span_zero
import Theorems.hex_93.hex_79.Thm_ThreeSum_SharedReportingBankLevels_switch_le
import Theorems.hex_da.hex_56.Thm_ThreeSum_SignedLeaf_mem_explicitMissing
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_b1.hex_fb.Thm_ThreeSum_SubsetStages_mem_suffix
import Theorems.hex_48.hex_d0.Thm_ThreeSum_SubsetStages_stageValue_all
import Theorems.hex_a5.hex_f5.Thm_ThreeSum_SubsetStages_stageValue_zero
import Theorems.hex_39.hex_0d.Thm_ThreeSum_SubsetStages_suffix_all
import Theorems.hex_2d.hex_8d.Thm_ThreeSum_SubsetStages_suffix_zero
import Theorems.hex_ca.hex_57.Thm_ThreeSum_SubsetTransport_reindex_map
import Theorems.hex_80.hex_f1.Thm_ThreeSum_Switch_candidates_nonempty
import Theorems.hex_1e.hex_74.Thm_ThreeSum_Switch_mem_candidates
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
attribute [local simp] ThreeSum.Switch.mem_candidates
set_option autoImplicit false
open ThreeSum ThreeSum.LightSharedReportingLevels
open Light SubsetAddress LightReportingPrefixCatalog LightReportingSuffixCatalog
open SharedReportingBankLayout SharedReportingBankData SharedReportingBankLevels
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
namespace ThreeSum.LightSharedReportingLevels
theorem _root_.solution {lim : Limits} {μ : ℕ → ℤ} {record base h J K baseL baseR cellL cellR B D d : ℕ}
    (f g : Finset (Fin (J * (512 * h))) → ℤ) (hw : (lim.space : ℤ) ≤ lim.word) (hK : K ≤ LightSwitchDepth.depth J + 1)
    (hrecords : record + 5 * K ≤ base) (hcellL : cellL < record) (hcellR : cellR < record)
    (hdataL : baseL + (J * (512 * h) + 1) * downsetCap (J * (512 * h)) (2 * h * J) ≤ record)
    (hdataR : baseR + (J * (512 * h) + 1) * downsetCap (J * (512 * h)) (2 * h * J) ≤ record)
    (R : Resources lim base h J K B D d) (hf : ∀ S, S.card ≤ 2 * h * J → |f S| ≤ B)
    (hg : ∀ S, S.card ≤ 2 * h * J → |g S| ≤ D) (hleftRead : μ cellL = (baseL : ℤ)) (hrightRead : μ cellR = (baseR : ℤ))
    (hstoredL : LightZetaStages.StoredThrough μ baseL (2 * h * J) f (J * (512 * h)))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (2 * h * J) g (J * (512 * h))) :
    Meets lim program 64 d [h, J, K, cellL, cellR, localChoose h, localPairs h, record, base] μ (time h J K)
      (fun result ν =>
        result = (baseAt base h J K : ℤ) ∧
          Built ν record base h J K f g ∧ Kept μ ν record ∧ KeptBut μ ν base record (5 * K)) :=
  by
  have hstate := R.state
  have hspace := R.space
  have hdepth := R.widthDepth
  have hbase : base ≤ lim.space := (Nat.le_add_right _ _).trans hspace
  have hKWord : (K : ℤ) ≤ lim.word := by omega
  have hJWord : (J : ℤ) ≤ lim.word := by omega
  have hconstants : (512 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body (p := 64) (by rfl : program[64]? = some (body 63 62))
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
    refine _root_.Light.Ends.setToThen (1 : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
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
    refine _root_.Light.Ends.setToThen (2 : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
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
    refine _root_.Light.Ends.setToThen (base : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  refine
    Ends.pieceThen
      (LightSharedReportingLoop.forSum (T := (∑ i ∈ Finset.range K, (roundTime h J i + 8)) + 6) (Q :=
        Inv μ record base h J K cellL cellR K f g) (Inv μ record base h J K cellL cellR · f g) K (roundTime h J) ?start
        ?round ?done ?bound hKWord
        (by
          simp only [Expr.cost]
          have hs : (∑ i ∈ Finset.range K, (1 + roundTime h J i + 7)) = ∑ i ∈ Finset.range K, (roundTime h J i + 8) :=
            by
            apply Finset.sum_congr rfl
            intro i hi
            omega
          omega))
      ?finish
  case start =>
    refine ⟨0, 0, 0, μ, ?_, Built.empty _ _ _ _ _ _ _, SameOn.refl, fun _ _ => rfl⟩
    simp only [SharedReportingBankLevels.count_zero, span_zero, baseAt_zero]
    simp [update_frame_setLocal]
    exact (frame_append_zeros [h, J, K, cellL, cellR, localChoose h, localPairs h, record, base, 1, 2, base, 0] 3).symm
  case round =>
    rintro i _ hi _ ⟨r, t, cut, ν, rfl, built, kept, keptBlock⟩
    have hiDepth : i ≤ LightSwitchDepth.depth J := by omega
    have hiJ := level_le hiDepth
    have hnext := baseAt_mono base h J (show i + 1 ≤ K by omega)
    have hcellSpace : finish (baseAt base h J i) h J i (boxCut h J i) ≤ lim.space :=
      by
      rw [finish_baseAt]
      exact hnext.trans hspace
    have hbefore := baseAt_mono base h J (show i ≤ K by omega)
    have hcurrent : baseAt base h J i ≤ lim.space := hbefore.trans hspace
    have hlocalSpace := (pair_scratch (baseAt base h J i) h J i (boxCut h J i)).trans hcellSpace
    have hwidthSpace := (table_scratch (baseAt base h J i) h J i (boxCut h J i)).trans hcellSpace
    have hW : J * (512 * h) ≤ lim.space := by omega
    have hL : 512 * h ≤ lim.space := by omega
    have hV : (J - i) * (512 * h) ≤ J * (512 * h) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hrV := residual_le_width h J i
    have hrNat : residual h J i ≤ lim.space := by omega
    have hrWord : (2 : ℤ) * (h : ℤ) * ((J : ℤ) - (i : ℤ)) ≤ lim.word := by
      simpa only [SharedReportingBankLevels.residual, Nat.cast_mul, Nat.cast_sub hiJ, Nat.cast_ofNat] using
        (Int.ofNat_le.mpr hrNat).trans hw
    have hrNZ : (0 : ℤ) ≤ (2 : ℤ) * (h : ℤ) * ((J : ℤ) - (i : ℤ)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Int.ofNat_le.mpr hiJ))
    have hN := count_mono h (show i + 1 ≤ K by omega)
    have hspan := span_mono h (show i + 1 ≤ K by omega)
    have hprod : (count h i : ℤ) * (localPairs h : ℤ) = (count h (i + 1) : ℤ) := by
      rw [SharedReportingBankLevels.count_succ, Nat.cast_mul]
    have hprodNZ : (0 : ℤ) ≤ (count h i : ℤ) * (localPairs h : ℤ) := by positivity
    have hspanEq := span_succ h i
    have hrecord : record + 5 * i + 5 ≤ baseAt base h J i :=
      by
      have hb : base ≤ baseAt base h J i := Nat.le_add_right _ _
      omega
    unfold roundTime
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen (residual h J i : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil,
              SharedReportingBankLevels.residual, Nat.cast_sub hiJ]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [SharedReportingBankLevels.residual, Nat.cast_sub hiJ] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, SharedReportingBankLevels.residual,
              Nat.cast_sub hiJ] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    have hs :=
      (ReportingHostRelocation.meets
            (LightSwitch.program_meets (μ := ν) (d := d + 1) hiJ (candidates_nonempty hiDepth) (R.switch i hi))
            LightSharedReportingCell.program).append
        [body 63 62]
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
      | refine _root_.Light.Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
      | refine _root_.Light.Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil,
              SharedReportingBankLevels.residual]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [SharedReportingBankLevels.residual] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 => omega
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, SharedReportingBankLevels.residual] <;> omega)
      on_goal -1 => (rintro actual νt ⟨hactual, hmem⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
    subst νt
    have hswitch := switch_le (h := h) hiDepth
    change Switch.switchIndex J i (residual h J i) ≤ residual h J i at hswitch
    have htWord : (switch h J i : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (hswitch.trans hrNat)).trans hw
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen (boxCut h J i : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, boxCut, switch,
              hactual]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [boxCut, switch, hactual] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, boxCut, switch, hactual] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    have hsourceL : LightZetaStages.StoredThrough ν baseL (2 * h * J) f (J * (512 * h)) :=
      LightSignedLeafBatch.storedThrough_of_on hstoredL (by intro a _ ha; exact kept a (by omega))
    have hsourceR : LightZetaStages.StoredThrough ν baseR (2 * h * J) g (J * (512 * h)) :=
      LightSignedLeafBatch.storedThrough_of_on hstoredR (by intro a _ ha; exact kept a (by omega))
    have hreadL : ν cellL = (baseL : ℤ) := (kept cellL hcellL).trans hleftRead
    have hreadR : ν cellR = (baseR : ℤ) := (kept cellR hcellR).trans hrightRead
    have hc :=
      ((LightSharedReportingCell.program_meets (μ := ν) (d := d + 1) (k := i) (boxCut := boxCut h J i) (baseL := baseL)
                (baseR := baseR) (cellL := cellL) (cellR := cellR) (free := baseAt base h J i) (rec := record + 5 * i)
                (B := B) (D := D) (t := switch h J i) hiJ f g hw hconstants hJWord ((boxCut_le h J i).trans hrV)
                (by omega) (by omega) (by omega) (by omega) hrecord hcellSpace R.powers (R.keys i hi) R.width
                (R.index i hi) (R.values i hi) htWord (pre_cut hiJ) hf hg hreadL hreadR hsourceL hsourceR
                (by have hh := R.pairDepth; omega) (by have hh := R.widthDepth; omega)
                (by have hh := R.sortDepth i hi; omega)).append
            (LightSwitch.program.map (ReportingHostRelocation.relocate LightSharedReportingCell.program.length))).append
        [body 63 62]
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
      | refine _root_.Light.Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
      | refine _root_.Light.Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hactual, switch]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [hactual, switch] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 => omega
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hactual, switch] <;> omega)
      on_goal -1 =>
        (rintro next ν₁ ⟨hnextFree, hentry, _, _, hkeepCell⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen (count h (i + 1) : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil,
              SharedReportingBankLevels.count_succ]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [SharedReportingBankLevels.count_succ] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, SharedReportingBankLevels.count_succ] <;> omega)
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
      refine _root_.Light.Ends.setToThen (prefixSpan h (i + 1) : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, span_succ]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [span_succ] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, span_succ] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    refine ⟨by simp, residual h J i, switch h J i, boxCut h J i, ν₁, ?_, ?_, ?_, ?_⟩
    · simp [update_frame_setLocal, hnextFree, finish_baseAt, hactual, switch]
    · exact built.append hiJ hentry hkeepCell (by omega)
    · intro a ha
      exact (hkeepCell a ⟨by omega, Or.inl (by omega)⟩).trans (kept a ha)
    · intro a ⟨ha, houtside⟩
      have hb : base ≤ baseAt base h J i := Nat.le_add_right _ _
      exact (hkeepCell a ⟨by omega, by rcases houtside with h | h <;> omega⟩).trans (keptBlock a ⟨ha, houtside⟩)
  case done =>
    rintro _ _ ⟨r, t, cut, ν, rfl, built, kept, keptBlock⟩
    exact ⟨r, t, cut, ν, rfl, built, kept, keptBlock⟩
  case bound =>
    rintro i _ _ _ ⟨r, t, cut, ν, rfl, _, _, _⟩
    ( (try have := _root_.Light.Std.space_le (by assumption))
      (try have := _root_.Light.Std.const_le (by assumption))
      simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
  case finish =>
    rintro _ ⟨r, t, cut, ν, rfl, built, kept, keptBlock⟩
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen (baseAt base h J K : ℕ) ?_ ?_ ?_
      on_goal -1 =>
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
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    exact ⟨rfl, built, kept, keptBlock⟩
end ThreeSum.LightSharedReportingLevels
