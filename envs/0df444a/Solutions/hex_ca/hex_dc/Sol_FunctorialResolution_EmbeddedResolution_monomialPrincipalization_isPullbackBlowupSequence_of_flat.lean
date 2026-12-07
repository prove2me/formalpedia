-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.monomialPrincipalization_isPullbackBlowupSequence_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:02:09.064576+00:00
-- url     : https://prove2.me/submissions/f518b9eb-c8bb-424f-8750-11d09dc8e580

import Mathlib
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_c1.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupFlatBaseChange
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_f9.hex_ed.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_DisjointCentersPullback
import Definitions.hex_37.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_SequenceOfBlowupsPullback
import Definitions.hex_b8.hex_34.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MapToEarlierScheme
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_95.hex_cb.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_LocallyMonomial
import Definitions.hex_eb.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialNearPoint
import Definitions.hex_15.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialCasePrincipalization
import Definitions.hex_c4.hex_76.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialBlowupIteration
import Definitions.hex_5f.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialInvariantDecrease
import Definitions.hex_ad.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BoundaryRelabeling
import Definitions.hex_61.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialCenterSmoothPullback
import Definitions.hex_98.hex_42.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonotoneInvariantSmoothPullback
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_3a.hex_f3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceTransforms
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_5f.hex_e5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalizationBaseChange
import Theorems.hex_f0.hex_bd.Thm_AlgebraicGeometry_Scheme_IdealSheafData_mem_support_comap
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_97.hex_95.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_exists_isPullback_of_flat
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_b4.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_center
import Theorems.hex_9e.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_length
import Theorems.hex_aa.hex_43.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_tower
import Theorems.hex_3f.hex_53.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_succ
import Theorems.hex_ea.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_zero
import Theorems.hex_7f.hex_47.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_succ
import Theorems.hex_ec.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_zero
import Theorems.hex_d1.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_controlledTransform_zero
import Theorems.hex_ae.hex_62.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_blowupMorphism_succ
import Theorems.hex_b9.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_blowupMorphism_zero
import Theorems.hex_2b.hex_c6.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_center_succ
import Theorems.hex_9f.hex_aa.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_center_zero
import Theorems.hex_14.hex_6e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_isoObjZero
import Theorems.hex_8b.hex_37.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_length
import Theorems.hex_88.hex_9f.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_schemeAt_succ
import Theorems.hex_33.hex_ba.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_prepend_schemeAt_zero
import Theorems.hex_3d.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_blowupMorphism
import Theorems.hex_24.hex_76.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_boundary
import Theorems.hex_8e.hex_c0.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_center
import Theorems.hex_ce.hex_70.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_ideal
import Theorems.hex_42.hex_60.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_length
import Theorems.hex_f4.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_d9.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toBlowupSequenceData
import Theorems.hex_6b.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_toMarkedBlowupSequenceData_toSequenceOfBlowups
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
import Theorems.hex_b7.hex_69.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inl
import Theorems.hex_65.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inr
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_e6.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inl
import Theorems.hex_3b.hex_07.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inr
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_5b.hex_11.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_IsPrefix_trans
import Theorems.hex_fc.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_length
import Theorems.hex_da.hex_43.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toBlowupSequenceData
import Theorems.hex_a9.hex_17.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toMarkedSequence_length
import Theorems.hex_ab.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_blowupMorphism_zero
import Theorems.hex_35.hex_53.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_boundary_one
import Theorems.hex_ba.hex_85.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_center_zero
import Theorems.hex_a2.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_ideal_one
import Theorems.hex_ad.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_monomialBlowupStep_projectionToBase_one
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_d4.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_IsAdmissible_isNoetherian
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_16.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_mk_eq_mk
import Theorems.hex_94.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_baseField
import Theorems.hex_a8.hex_e1.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_boundary
import Theorems.hex_1e.hex_05.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_dim
import Theorems.hex_de.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_ideal
import Theorems.hex_c3.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_mult
import Theorems.hex_a3.hex_39.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_scheme
import Theorems.hex_c1.hex_dc.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_structureMorphism
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_b0.hex_68.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_IsComponentCompatiblePullback_of_flat
import Theorems.hex_05.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_depth
import Theorems.hex_ec.hex_6f.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_indices
import Theorems.hex_69.hex_88.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_le_iff
import Theorems.hex_0b.hex_60.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_order
import Theorems.hex_10.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_sortedIndices
import Theorems.hex_1b.hex_39.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_comap_monomialCenter_eq_top
import Theorems.hex_c1.hex_a8.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_isLocallyMonomialTriple_withBoundary
import Theorems.hex_46.hex_ab.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_lexMaxIndices_pullbackOverField_eq_image
import Theorems.hex_43.hex_2c.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_minIndexCard_eq_of_sameNontrivialBoundary
import Theorems.hex_6a.hex_84.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_minIndexCard_ne_zero_and_le_pullbackOverField
import Theorems.hex_fd.hex_20.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_minIndexCard_pullbackOverField_eq_zero_or_centerInvariant_le
import Theorems.hex_67.hex_83.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_monomialCenter_eq_of_sameNontrivialBoundary
import Theorems.hex_5e.hex_01.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_monomialCenter_pullbackOverField_eq_comap
import Theorems.hex_db.hex_07.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackAlongIndex_val
import Theorems.hex_d8.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackIndexSymm_pullbackIndex
import Theorems.hex_04.hex_42.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackIndexSymm_val
import Theorems.hex_6b.hex_74.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackIndex_pullbackIndexSymm
import Theorems.hex_1f.hex_dd.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackIndex_val
import Theorems.hex_35.hex_20.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_succ
import Theorems.hex_16.hex_ac.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_zero
import Theorems.hex_82.hex_04.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_maxOrderReduction
import Theorems.hex_d5.hex_52.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_orderReduction
import Theorems.hex_f7.hex_a7.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_ideal_boundary_last_eq_comap_lastMap
import Theorems.hex_ee.hex_bf.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_isPullbackSequenceOfBlowups
import Theorems.hex_4f.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChangeTowerObjZeroIso_hom
import Theorems.hex_90.hex_85.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_blowupMorphism
import Theorems.hex_1a.hex_30.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_center
import Theorems.hex_85.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_isoObjZero_hom
import Theorems.hex_7d.hex_44.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_length
import Theorems.hex_16.hex_54.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_schemeAt
import Theorems.hex_49.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_nontrivialIndex_zero
import Theorems.hex_58.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_center
import Theorems.hex_c2.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_length
import Theorems.hex_fd.hex_47.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_schemeAt
import Theorems.hex_7c.hex_e5.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_center
import Theorems.hex_a0.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_length
import Theorems.hex_76.hex_20.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_boundary
import Theorems.hex_b8.hex_ad.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_ideal
import Theorems.hex_5c.hex_42.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_mult
import Theorems.hex_c0.hex_ce.Thm_FunctorialResolution_EmbeddedResolution_blowupTriple_scheme
import Theorems.hex_85.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_coe_complOpensOfIsClosed
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_24.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_boundary
import Theorems.hex_65.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_center
import Theorems.hex_13.hex_97.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_ideal
import Theorems.hex_cf.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_length
import Theorems.hex_a4.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_7f.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_schemeAt
import Theorems.hex_91.hex_62.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
import Theorems.hex_1c.hex_49.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toMarkedSequence_length
import Theorems.hex_ab.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_id
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_f2.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_isAdmissibleCenter_of_minIndexCard_tripleAtLastBlowup_ne_zero
import Theorems.hex_bc.hex_1d.Thm_FunctorialResolution_EmbeddedResolution_isLocallyMonomialTriple_tripleAtLastBlowup_monomialIterate
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_36.hex_36.Thm_FunctorialResolution_EmbeddedResolution_minIndexCard_monomialIterateFromEmpty_stallIndex_eq_zero
import Theorems.hex_77.hex_6f.Thm_FunctorialResolution_EmbeddedResolution_minIndexCard_tripleAtLastBlowup_ne_zero_of_isAdmissibleCenter
import Theorems.hex_2f.hex_6e.Thm_FunctorialResolution_EmbeddedResolution_monomialPrincipalization_apply
import Theorems.hex_e0.hex_59.Thm_FunctorialResolution_EmbeddedResolution_monomialStallIndex_eq_of_isStationaryAt
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_94.hex_95.Thm_FunctorialResolution_EmbeddedResolution_tripleAtLastBlowup_baseField
import Theorems.hex_48.hex_8c.Thm_FunctorialResolution_EmbeddedResolution_tripleAtLastBlowup_boundary
import Theorems.hex_47.hex_3f.Thm_FunctorialResolution_EmbeddedResolution_tripleAtLastBlowup_ideal
import Theorems.hex_ce.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_tripleAtLastBlowup_mult
import Theorems.hex_57.hex_df.Thm_FunctorialResolution_EmbeddedResolution_tripleAtLastBlowup_scheme
import Theorems.hex_0f.hex_2c.Thm_FunctorialResolution_EmbeddedResolution_tripleAtLastBlowup_structureMorphism
import Theorems.hex_1e.hex_54.Thm_FunctorialResolution_EmbeddedResolution_unitMultiIndex_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.blowupSequence_tower
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.discardedUnion_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.discardedUnion_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.controlledTransform_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_blowupMorphism_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_blowupMorphism_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_center_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_center_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_isoObjZero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.prepend_schemeAt_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupSequenceData.toMarkedBlowupSequenceData_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.monomialBlowupStep_blowupMorphism_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.monomialBlowupStep_boundary_one
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.monomialBlowupStep_center_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.monomialBlowupStep_ideal_one
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.monomialBlowupStep_projectionToBase_one
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_lastIdeal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_depth
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_indices
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_order
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_sortedIndices
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackAlongIndex_val
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackIndexSymm_pullbackIndex
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackIndexSymm_val
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackIndex_pullbackIndexSymm
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackIndex_val
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_maxOrderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_orderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChangeTowerObjZeroIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_isoObjZero_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.nontrivialIndex_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.blowupTriple_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.coe_complOpensOfIsClosed
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_projectionToBase
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
attribute [local simp] FunctorialResolution.EmbeddedResolution.emptyMarkedBlowupSequenceData_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.exceptionalIdeal_id
attribute [local simp] FunctorialResolution.EmbeddedResolution.idealSheafColon_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.intersectionIdeal_eq_iSup
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate
attribute [local simp] FunctorialResolution.EmbeddedResolution.preimageOpensIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def
attribute [local simp] FunctorialResolution.EmbeddedResolution.tripleAtLastBlowup_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.tripleAtLastBlowup_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.tripleAtLastBlowup_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.tripleAtLastBlowup_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.tripleAtLastBlowup_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.tripleAtLastBlowup_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.unitMultiIndex_apply


section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem false_of_mem_support_top {X : Scheme.{u}} (y : ↥X)
    (h : y ∈ (⊤ : X.IdealSheafData).support) : False := by
  have hb : (⊤ : X.IdealSheafData).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl
  rw [hb] at h
  have h' : y ∈ ((⊥ : TopologicalSpace.Closeds ↥X) : Set ↥X) := h
  rw [TopologicalSpace.Closeds.coe_bot] at h'
  simp at h'
private theorem false_of_mem_support_of_comap_eq_top {A B : Scheme.{u}} (u : B ⟶ A)
    (I : A.IdealSheafData) (htop : I.comap u = ⊤) (y : ↥B) (hz : u.base y ∈ I.support) : False := by
  have hmem : y ∈ (I.comap u).support := Scheme.IdealSheafData.mem_support_comap.mpr hz
  rw [htop] at hmem
  exact false_of_mem_support_top y hmem
private theorem flat_lastMap {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Flat φ] {s' : SequenceOfBlowups X'} {s : SequenceOfBlowups X}
    (c : SequenceOfBlowupsPullback φ s' s) : AlgebraicGeometry.Flat c.lastMap :=
  MorphismProperty.of_isPullback c.isPullback_lastMap.flip inferInstance
private theorem isNoetherian_schemeAt_of_le_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hX : AlgebraicGeometry.IsNoetherian X) (d : MarkedBlowupSequenceData p I m E) :
    ∀ i ≤ d.length, AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have : AlgebraicGeometry.IsNoetherian X := hX
  intro i
  induction i with
  | zero =>
      intro _
      exact isNoetherian_of_iso d.toBlowupSequenceData.isoZero.symm
  | succ n ih =>
      intro hn
      have : AlgebraicGeometry.IsNoetherian (d.obj n) := ih (le_of_lt hn)
      exact isNoetherian_of_isBlowupAlongIdealSheaf (d.toBlowupSequenceData.isBlowup n hn)
private theorem centerAtLast_ne_top_of_isAdmissibleCenter {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (h : MarkedBlowupSequenceData.IsAdmissibleCenter s) : s.centerAtLast ≠ ⊤ := h.1
private theorem length_monomialIterateFromEmpty_zero (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u}) :
    (monomialIterateFromEmpty hinv T 0).length = 0 := emptyMarkedBlowupSequenceData_length _ _ _ _
private theorem nonempty_sequenceOfBlowupsPullback_of_length_eq_one {A B : Scheme.{u}} (φ : B ⟶ A)
    (t : BlowupSequenceData A) (t' : BlowupSequenceData B) (ht : t.length = 1) (ht' : t'.length = 1)
    (ψ : t'.obj 0 ⟶ t.obj 0)
    (hψ : t'.isoZero.hom ≫ φ ≫ t.isoZero.inv = ψ) (hflat : AlgebraicGeometry.Flat ψ)
    (hcen : t'.center 0 = (t.center 0).comap ψ) (hne : t'.center 0 ≠ ⊤) :
    Nonempty (SequenceOfBlowupsPullback φ t'.toSequenceOfBlowups t.toSequenceOfBlowups) := by
  have := hflat
  have hlt : (0 : ℕ) < t.length := by rw [ht]; omega
  have hlt' : (0 : ℕ) < t'.length := by rw [ht']; omega
  have hB : Blowup.IsBlowupAlongIdealSheaf (t.map 0) (t.center 0) := t.isBlowup 0 hlt
  have hB' : Blowup.IsBlowupAlongIdealSheaf (t'.map 0) ((t.center 0).comap ψ) := by
    have h := t'.isBlowup 0 hlt'
    rwa [hcen] at h
  obtain ⟨qq, -, hqq⟩ := hB.exists_isPullback_of_flat ψ hB'
  refine ⟨SequenceOfBlowupsPullback.ofLengthOne φ t t' ht ht' qq ?_ ?_ hne⟩
  · rw [hψ]
    exact hqq
  · rw [hψ]
    exact hcen
private theorem nonempty_sequenceOfBlowupsPullback_blowupAtCenter_of_comap_eq_top {k₁ k₂ : Type u}
    [Field k₁] [Field k₂] {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : ComapIsoInvariance.{u}) (S : MarkedBlowupSequenceData p₁ I₁ m₁ E₁)
    (S' : MarkedBlowupSequenceData p₂ I₂ m₂ E₂) (hS : MarkedBlowupSequenceData.IsAdmissibleCenter S)
    (c : SequenceOfBlowupsPullback g S'.toSequenceOfBlowups S.toSequenceOfBlowups)
    (htop : (S.centerAtLast).comap c.lastMap = ⊤) :
    Nonempty (SequenceOfBlowupsPullback g S'.toSequenceOfBlowups (MarkedBlowupSequenceData.blowupAtCenter hinv S).toSequenceOfBlowups) := by
  have := hg
  have : AlgebraicGeometry.Flat c.lastMap := flat_lastMap c
  have hmiss : ∀ i : ℕ, i < (S.monomialBlowupStep hS).toBlowupSequenceData.length →
      ∀ z : ↥((S.monomialBlowupStep hS).toBlowupSequenceData.obj i),
        z ∈ ((S.monomialBlowupStep hS).toBlowupSequenceData.center i).support →
        ∀ y : ↥(S'.obj S'.length),
          c.lastMap.base y ≠ ((S.monomialBlowupStep hS).toBlowupSequenceData.projectionToBase i).base z := by
    intro i hi z hz y heq
    have hlen : (S.monomialBlowupStep hS).toBlowupSequenceData.length = 1 :=
      MarkedBlowupSequenceData.monomialBlowupStep_length ..
    have hi0 : i = 0 := by omega
    subst hi0
    have hzz : ((S.monomialBlowupStep hS).toBlowupSequenceData.projectionToBase 0).base z ∈ S.centerAtLast.support := hz
    have hz2 : c.lastMap.base y ∈ S.centerAtLast.support := by
      rw [heq]
      exact hzz
    exact false_of_mem_support_of_comap_eq_top c.lastMap S.centerAtLast htop y hz2
  have hE0 : (emptyMarkedBlowupSequenceData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupSequenceData.length = 0 := emptyMarkedBlowupSequenceData_length _ _ _ _
  have e := SequenceOfBlowupsPullback.ofCentersMissImage c.lastMap (S.monomialBlowupStep hS).toBlowupSequenceData hmiss
    (emptyMarkedBlowupSequenceData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupSequenceData hE0
  have c2 := SequenceOfBlowupsPullback.concat S.toBlowupSequenceData (S.monomialBlowupStep hS).toBlowupSequenceData
    S'.toBlowupSequenceData
    (emptyMarkedBlowupSequenceData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupSequenceData c e
  refine ⟨?_⟩
  rw [MarkedBlowupSequenceData.blowupAtCenter_eq_append hinv S hS, MarkedBlowupSequenceData.append_toBlowupSequenceData]
  exact SequenceOfBlowupsPullback.ofConcatLengthZero g S'.toBlowupSequenceData
    (S.appendToBlowupSequenceData (S.monomialBlowupStep hS)).toSequenceOfBlowups
    (emptyMarkedBlowupSequenceData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupSequenceData hE0 c2
private theorem nonempty_sequenceOfBlowupsPullback_blowupAtCenter {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : ComapIsoInvariance.{u}) (S : MarkedBlowupSequenceData p₁ I₁ m₁ E₁)
    (S' : MarkedBlowupSequenceData p₂ I₂ m₂ E₂) (hS : MarkedBlowupSequenceData.IsAdmissibleCenter S)
    (hS' : MarkedBlowupSequenceData.IsAdmissibleCenter S') (c : SequenceOfBlowupsPullback g S'.toSequenceOfBlowups S.toSequenceOfBlowups)
    (hcen : S'.centerAtLast = (S.centerAtLast).comap c.lastMap) :
    Nonempty (SequenceOfBlowupsPullback g (MarkedBlowupSequenceData.blowupAtCenter hinv S').toSequenceOfBlowups
      (MarkedBlowupSequenceData.blowupAtCenter hinv S).toSequenceOfBlowups) := by
  have := hg
  have : AlgebraicGeometry.Flat c.lastMap := flat_lastMap c
  have h1 : (S'.monomialBlowupStep hS').toBlowupSequenceData.isoZero.hom ≫ c.lastMap ≫
      (S.monomialBlowupStep hS).toBlowupSequenceData.isoZero.inv
      = c.lastMap ≫ (S.monomialBlowupStep hS).toBlowupSequenceData.isoZero.inv :=
    Category.id_comp _
  have h2 : c.lastMap ≫ (S.monomialBlowupStep hS).toBlowupSequenceData.isoZero.inv = c.lastMap :=
    Category.comp_id _
  have hconj : (S'.monomialBlowupStep hS').toBlowupSequenceData.isoZero.hom ≫ c.lastMap ≫
      (S.monomialBlowupStep hS).toBlowupSequenceData.isoZero.inv = c.lastMap := h1.trans h2
  obtain ⟨e⟩ := nonempty_sequenceOfBlowupsPullback_of_length_eq_one c.lastMap
    (S.monomialBlowupStep hS).toBlowupSequenceData
    (S'.monomialBlowupStep hS').toBlowupSequenceData (MarkedBlowupSequenceData.monomialBlowupStep_length ..)
    (MarkedBlowupSequenceData.monomialBlowupStep_length ..) c.lastMap hconj
    (flat_lastMap c) hcen (centerAtLast_ne_top_of_isAdmissibleCenter S' hS')
  refine ⟨?_⟩
  rw [MarkedBlowupSequenceData.blowupAtCenter_eq_append hinv S hS,
    MarkedBlowupSequenceData.blowupAtCenter_eq_append hinv S' hS',
    MarkedBlowupSequenceData.append_toBlowupSequenceData, MarkedBlowupSequenceData.append_toBlowupSequenceData]
  exact SequenceOfBlowupsPullback.concat S.toBlowupSequenceData (S.monomialBlowupStep hS).toBlowupSequenceData
    S'.toBlowupSequenceData (S'.monomialBlowupStep hS').toBlowupSequenceData c e
private theorem minIndexCard_ne_zero_and_monomialCenter_comap_of_flat (hGeom : MonomialGeometryHypotheses.{u})
    (Tn : MarkedIdealWithBoundary.{u})
    (Yj : Scheme.{u}) (k' : Type u) [instk' : Field k'] (qj : Yj ⟶ Spec (CommRingCat.of k'))
    (φ : Yj ⟶ Tn.scheme) (hφ : AlgebraicGeometry.Flat φ)
    (I' : Yj.IdealSheafData) (E2 : List Yj.IdealSheafData)
    (hTn : MonomialCenter.IsLocallyMonomialTriple Tn)
    (hTj : MonomialCenter.IsLocallyMonomialTriple (@MarkedIdealWithBoundary.mk k' instk' Yj qj I' Tn.mult E2))
    (hI' : I' = Tn.ideal.comap φ)
    (hE2 : MarkedIdealWithBoundary.SameNontrivialBoundary E2 (Tn.boundary.map fun D => D.comap φ))
    (hordφ : ∀ (A : Tn.scheme.IdealSheafData) (y : ↥Yj),
      orderAt (A.comap φ) y = orderAt A (φ y)) :
    (minIndexCard I' Tn.mult E2 ≠ 0 → minIndexCard Tn.ideal Tn.mult Tn.boundary ≠ 0) ∧
      (minIndexCard Tn.ideal Tn.mult Tn.boundary ≠ 0 →
        ((monomialCenter Tn.ideal Tn.mult Tn.boundary).comap φ = ⊤ ∨
          (minIndexCard I' Tn.mult E2 ≠ 0 ∧
            monomialCenter I' Tn.mult E2 = (monomialCenter Tn.ideal Tn.mult Tn.boundary).comap φ))) := by
  classical
  have := hφ
  subst hI'
  have htrip : (@MarkedIdealWithBoundary.mk k' instk' Yj qj (Tn.ideal.comap φ) Tn.mult E2).withBoundary
      (Tn.boundary.map fun D => D.comap φ) = Tn.pullbackOverField Yj k' qj φ :=
    MarkedIdealWithBoundary.mk_eq_mk Yj Tn.mult rfl rfl rfl
  have hTpb : MonomialCenter.IsLocallyMonomialTriple (Tn.pullbackOverField Yj k' qj φ) := by
    rw [← htrip]
    exact MonomialCenter.isLocallyMonomialTriple_withBoundary hGeom _ hTj _ hE2
  have hP : MonomialCenter.IsComponentCompatiblePullback Tn Yj k' qj φ :=
    MonomialCenter.IsComponentCompatiblePullback.of_flat hGeom Tn hTn.valid Yj k' qj φ hTpb.valid hordφ
  have hmin : minIndexCard (Tn.pullbackOverField Yj k' qj φ).ideal (Tn.pullbackOverField Yj k' qj φ).mult
      (Tn.pullbackOverField Yj k' qj φ).boundary = minIndexCard (Tn.ideal.comap φ) Tn.mult E2 :=
    (MonomialCenter.minIndexCard_eq_of_sameNontrivialBoundary (Tn.ideal.comap φ) Tn.mult hE2).symm
  have hcenpb : monomialCenter (Tn.pullbackOverField Yj k' qj φ).ideal (Tn.pullbackOverField Yj k' qj φ).mult
      (Tn.pullbackOverField Yj k' qj φ).boundary = monomialCenter (Tn.ideal.comap φ) Tn.mult E2 :=
    (MonomialCenter.monomialCenter_eq_of_sameNontrivialBoundary (Tn.ideal.comap φ) Tn.mult hE2).symm
  refine ⟨?_, ?_⟩
  · intro hne
    have hne' : minIndexCard (Tn.pullbackOverField Yj k' qj φ).ideal (Tn.pullbackOverField Yj k' qj φ).mult
        (Tn.pullbackOverField Yj k' qj φ).boundary ≠ 0 := by
      rw [hmin]
      exact hne
    exact (MonomialCenter.minIndexCard_ne_zero_and_le_pullbackOverField hGeom Tn Yj k' qj φ hTn hTpb hP hne').1
  · intro h0
    by_cases hz : minIndexCard (Tn.pullbackOverField Yj k' qj φ).ideal (Tn.pullbackOverField Yj k' qj φ).mult
        (Tn.pullbackOverField Yj k' qj φ).boundary = 0
    · exact Or.inl (MonomialCenter.comap_monomialCenter_eq_top hGeom Tn Yj k' qj φ hTn hTpb hP h0
        (Or.inl hz))
    · have hle := (MonomialCenter.minIndexCard_pullbackOverField_eq_zero_or_centerInvariant_le hGeom Tn Yj k' qj φ hTn hTpb
        hP).resolve_left hz
      rw [MonomialCenter.centerInvariant_le_iff] at hle
      rcases hle with hlt | ⟨hm, hx, hs⟩
      · exact Or.inl (MonomialCenter.comap_monomialCenter_eq_top hGeom Tn Yj k' qj φ hTn hTpb hP h0
          (Or.inr hlt))
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← hmin]
          exact hz
        · rw [← hcenpb]
          exact MonomialCenter.monomialCenter_pullbackOverField_eq_comap hGeom Tn Yj k' qj φ hTn hTpb hP
            hm.symm hx.symm
            (MonomialCenter.lexMaxIndices_pullbackOverField_eq_image Tn Yj k' qj φ hs)
private theorem sequenceOfBlowupsPullback_blowupAtCenter_cases
    (hGeom : MonomialGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary E' (T.boundary.map fun D => D.comap g))
    (hT' : MonomialCenter.IsLocallyMonomialTriple (T.pullbackWithBoundary Y k' q g E'))
    (hord : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structMap = pB →
      ∀ (IB : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedIdealWithBoundary.mk T.base T.instField B pB IB T.mult EB).IsAdmissible →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z))
    (S : MarkedBlowupSequenceData T.structMap T.ideal T.mult T.boundary)
    (S' : MarkedBlowupSequenceData (T.pullbackWithBoundary Y k' q g E').structMap
      (T.pullbackWithBoundary Y k' q g E').ideal (T.pullbackWithBoundary Y k' q g E').mult
      (T.pullbackWithBoundary Y k' q g E').boundary)
    (hTn : MonomialCenter.IsLocallyMonomialTriple (tripleAtLastBlowup T S))
    (hTj : MonomialCenter.IsLocallyMonomialTriple
      (tripleAtLastBlowup (T.pullbackWithBoundary Y k' q g E') S'))
    (c : SequenceOfBlowupsPullback g S'.toSequenceOfBlowups S.toSequenceOfBlowups) :
    (MarkedBlowupSequenceData.IsAdmissibleCenter S' →
        minIndexCard (tripleAtLastBlowup T S).ideal (tripleAtLastBlowup T S).mult
          (tripleAtLastBlowup T S).boundary ≠ 0) ∧
      (MarkedBlowupSequenceData.IsAdmissibleCenter S →
        Nonempty (SequenceOfBlowupsPullback g S'.toSequenceOfBlowups
            (MarkedBlowupSequenceData.blowupAtCenter hinv S).toSequenceOfBlowups) ∨
          (MarkedBlowupSequenceData.IsAdmissibleCenter S' ∧
            Nonempty (SequenceOfBlowupsPullback g
              (MarkedBlowupSequenceData.blowupAtCenter hinv S').toSequenceOfBlowups
              (MarkedBlowupSequenceData.blowupAtCenter hinv S).toSequenceOfBlowups))) := by
  classical
  have hfl1 : AlgebraicGeometry.Flat g := hg
  have hfl2 : @AlgebraicGeometry.Flat (T.pullbackWithBoundary Y k' q g E').scheme T.scheme g := hg
  have hflt : AlgebraicGeometry.Flat c.lastMap := flat_lastMap c
  have hN : ∀ i : ℕ, i ≤ S.length → AlgebraicGeometry.IsNoetherian (S.obj i) :=
    isNoetherian_schemeAt_of_le_length hT.valid.isNoetherian S
  have hN' : ∀ i : ℕ, i ≤ S'.length → AlgebraicGeometry.IsNoetherian (S'.obj i) :=
    isNoetherian_schemeAt_of_le_length hT'.valid.isNoetherian S'
  obtain ⟨hIdeal, hboundary⟩ := SequenceOfBlowupsPullback.ideal_boundary_last_eq_comap_lastMap S S' c rfl hE hN hN'
  have hsq : IsPullback c.lastMap (S'.proj S'.length) (S.proj S.length) g := by
    rw [MarkedBlowupSequenceData.projectionToBase_eq_toSequenceOfBlowups S S.length,
      MarkedBlowupSequenceData.projectionToBase_eq_toSequenceOfBlowups S' S'.length]
    exact c.isPullback_lastMap
  have hordφ : ∀ (A : (S.obj S.length).IdealSheafData) (y : ↥(S'.obj S'.length)),
      orderAt (A.comap c.lastMap) y = orderAt A (c.lastMap y) :=
    fun A y => hord (S.obj S.length) (S.proj S.length) (S.proj S.length ≫ T.structMap) rfl
      (S.ideal S.length) (S.boundary S.length) hTn.valid (S'.obj S'.length) c.lastMap
      (S'.proj S'.length) hsq A y
  have hminCard := minIndexCard_ne_zero_and_monomialCenter_comap_of_flat hGeom (tripleAtLastBlowup T S)
    (S'.obj S'.length) k' (S'.proj S'.length ≫ q) c.lastMap
    (flat_lastMap c) (S'.ideal S'.length) (S'.boundary S'.length)
    hTn hTj hIdeal hboundary hordφ
  refine ⟨fun hok' => hminCard.1
    (minIndexCard_tripleAtLastBlowup_ne_zero_of_isAdmissibleCenter (T.pullbackWithBoundary Y k' q g E') S' hok'), ?_⟩
  intro hok
  have h0 := minIndexCard_tripleAtLastBlowup_ne_zero_of_isAdmissibleCenter T S hok
  rcases hminCard.2 h0 with hmiss | ⟨hne', hcenEq⟩
  · exact Or.inl
      (nonempty_sequenceOfBlowupsPullback_blowupAtCenter_of_comap_eq_top g hg hinv S S' hok c hmiss)
  · have hok' : MarkedBlowupSequenceData.IsAdmissibleCenter S' :=
      isAdmissibleCenter_of_minIndexCard_tripleAtLastBlowup_ne_zero hGeom (T.pullbackWithBoundary Y k' q g E') S'
        hTj hne'
    exact Or.inr ⟨hok', nonempty_sequenceOfBlowupsPullback_blowupAtCenter g hg hinv S S' hok hok' c hcenEq⟩
private theorem exists_sequenceOfBlowupsPullback_monomialIterateFromEmpty
    (hGeom : MonomialGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary E' (T.boundary.map fun D => D.comap g))
    (hT' : MonomialCenter.IsLocallyMonomialTriple (T.pullbackWithBoundary Y k' q g E'))
    (hord : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structMap = pB →
      ∀ (IB : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedIdealWithBoundary.mk T.base T.instField B pB IB T.mult EB).IsAdmissible →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z))
    (n : ℕ) :
    n ≤ monomialStallIndexOfTriple hinv T →
    ∃ j : ℕ,
      (∀ j' : ℕ, j' < j →
        MarkedBlowupSequenceData.IsAdmissibleCenter (monomialIterateFromEmpty hinv (T.pullbackWithBoundary Y k' q g E') j')) ∧
      Nonempty (SequenceOfBlowupsPullback g
        (monomialIterateFromEmpty hinv (T.pullbackWithBoundary Y k' q g E') j).toSequenceOfBlowups
        (monomialIterateFromEmpty hinv T n).toSequenceOfBlowups) := by
  have := hg
  induction n with
  | zero =>
    intro _
    refine ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero j'), ⟨?_⟩⟩
    refine SequenceOfBlowupsPullback.ofCentersMissImage g (monomialIterateFromEmpty hinv T 0).toBlowupSequenceData ?_
      (monomialIterateFromEmpty hinv (T.pullbackWithBoundary Y k' q g E') 0).toBlowupSequenceData
      (length_monomialIterateFromEmpty_zero hinv (T.pullbackWithBoundary Y k' q g E'))
    intro i hi
    exact absurd hi (by rw [length_monomialIterateFromEmpty_zero hinv T]; exact Nat.not_lt_zero i)
  | succ n ih =>
    intro hn
    have hn' : n < monomialStallIndexOfTriple hinv T := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    obtain ⟨j, hjstep, hc⟩ := ih (le_of_lt hn')
    obtain ⟨c⟩ := hc
    have hok : MarkedBlowupSequenceData.IsAdmissibleCenter (monomialIterateFromEmpty hinv T n) :=
      isAdmissibleCenter_of_lt_monomialStallIndex hinv T.structMap T.ideal T.mult T.boundary n hn'
    rcases (sequenceOfBlowupsPullback_blowupAtCenter_cases hGeom hinv T Y k' q g hg E' hT hE hT' hord
      (monomialIterateFromEmpty hinv T n)
      (monomialIterateFromEmpty hinv (T.pullbackWithBoundary Y k' q g E') j)
      (isLocallyMonomialTriple_tripleAtLastBlowup_monomialIterate hGeom hinv T hT n)
      (isLocallyMonomialTriple_tripleAtLastBlowup_monomialIterate hGeom hinv
        (T.pullbackWithBoundary Y k' q g E') hT' j) c).2 hok with h | ⟨hok', h⟩
    · exact ⟨j, hjstep, h⟩
    · refine ⟨j + 1, ?_, h⟩
      intro j' hj'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with h1 | h1
      · exact hjstep j' h1
      · rw [h1]
        exact hok'
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution
    (hGeom : MonomialGeometryHypotheses.{u}) (hinv : ComapIsoInvariance.{u}) (T : MarkedIdealWithBoundary.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (E' : List Y.IdealSheafData)
    (hT : MonomialCenter.IsLocallyMonomialTriple T)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary E' (T.boundary.map fun D => D.comap g))
    (hT' : MonomialCenter.IsLocallyMonomialTriple (T.pullbackWithBoundary Y k' q g E'))
    (hord : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structMap = pB →
      ∀ (IB : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@MarkedIdealWithBoundary.mk T.base T.instField B pB IB T.mult EB).IsAdmissible →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z)) :
    IsPullbackBlowupSequence g
      (monomialPrincipalization hinv (T.pullbackWithBoundary Y k' q g E')).toSequenceOfBlowups
      (monomialPrincipalization hinv T).toSequenceOfBlowups := by
  classical
  have hg : AlgebraicGeometry.Flat g := inferInstance
  obtain ⟨j, hjstep, hc⟩ := exists_sequenceOfBlowupsPullback_monomialIterateFromEmpty hGeom hinv T Y k' q g hg E'
    hT hE hT' hord (monomialStallIndexOfTriple hinv T) le_rfl
  obtain ⟨c⟩ := hc
  have hstall : ¬ MarkedBlowupSequenceData.IsAdmissibleCenter
      (monomialIterateFromEmpty hinv (T.pullbackWithBoundary Y k' q g E') j) := by
    intro hok'
    refine (sequenceOfBlowupsPullback_blowupAtCenter_cases hGeom hinv T Y k' q g hg E' hT hE hT' hord
      (monomialIterateFromEmpty hinv T (monomialStallIndexOfTriple hinv T))
      (monomialIterateFromEmpty hinv (T.pullbackWithBoundary Y k' q g E') j)
      (isLocallyMonomialTriple_tripleAtLastBlowup_monomialIterate hGeom hinv T hT
        (monomialStallIndexOfTriple hinv T))
      (isLocallyMonomialTriple_tripleAtLastBlowup_monomialIterate hGeom hinv
        (T.pullbackWithBoundary Y k' q g E') hT' j) c).1 hok' ?_
    exact minIndexCard_monomialIterateFromEmpty_stallIndex_eq_zero hGeom hinv T hT
  have hjeq : monomialStallIndex hinv (T.pullbackWithBoundary Y k' q g E').structMap
      (T.pullbackWithBoundary Y k' q g E').ideal (T.pullbackWithBoundary Y k' q g E').mult
      (T.pullbackWithBoundary Y k' q g E').boundary = j :=
    monomialStallIndex_eq_of_isStationaryAt hinv (T.pullbackWithBoundary Y k' q g E').structMap
      (T.pullbackWithBoundary Y k' q g E').ideal (T.pullbackWithBoundary Y k' q g E').mult
      (T.pullbackWithBoundary Y k' q g E').boundary j
      ((MarkedBlowupSequenceData.isStationaryAt_iff_not_isAdmissibleCenter hinv
        (emptyMarkedBlowupSequenceData (T.pullbackWithBoundary Y k' q g E').structMap
          (T.pullbackWithBoundary Y k' q g E').ideal (T.pullbackWithBoundary Y k' q g E').mult
          (T.pullbackWithBoundary Y k' q g E').boundary) j).mpr hstall) hjstep
  rw [monomialPrincipalization_apply, monomialPrincipalization_apply, monomialBlowupSeq_eq_monomialBlowupIterate,
    monomialBlowupSeq_eq_monomialBlowupIterate, hjeq]
  exact SequenceOfBlowupsPullback.isPullbackSequenceOfBlowups c
end FunctorialResolution.EmbeddedResolution
