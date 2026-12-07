-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.intersectionComponents_transformedBoundary_of_isBlowupAlongIdealSheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:44:58.214086+00:00
-- url     : https://prove2.me/submissions/70cae011-05b1-49d9-81ec-c02131baa614

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_df.hex_2d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_TotalTransform
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_2c.hex_77.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_StrictTransformComponents
import Definitions.hex_f2.hex_be.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_ComponentUnionIdeal
import Definitions.hex_8c.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CoordinateSubspaceIdeal
import Definitions.hex_40.hex_f2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_IntersectionComponents
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_f3.hex_3f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_TransformedBoundaryComponents
import Theorems.hex_b7.hex_36.Thm_FunctorialResolution_EmbeddedResolution_transformedBoundary_get_strictTransformIndex
import Theorems.hex_13.hex_27.Thm_FunctorialResolution_EmbeddedResolution_mem_support_intersectionIdeal_iff
import Theorems.hex_d2.hex_61.Thm_FunctorialResolution_EmbeddedResolution_mem_support_strictTransform_iff_of_notMem_support
import Theorems.hex_32.hex_44.Thm_FunctorialResolution_EmbeddedResolution_mem_support_intersectionIdeal_transformedBoundary_iff
import Theorems.hex_31.hex_7b.Thm_AlgebraicGeometry_Scheme_exists_affineOpens_mem_le
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_b4.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_center
import Theorems.hex_9e.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_length
import Theorems.hex_aa.hex_43.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_blowupSequence_tower
import Theorems.hex_3f.hex_53.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_succ
import Theorems.hex_ea.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_discardedUnion_zero
import Theorems.hex_7f.hex_47.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_succ
import Theorems.hex_ec.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_zero
import Theorems.hex_d5.hex_03.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictToStrictTransform_domain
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
import Theorems.hex_fc.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_length
import Theorems.hex_da.hex_43.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toBlowupSequenceData
import Theorems.hex_a9.hex_17.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toMarkedSequence_length
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_d4.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_IsAdmissible_isNoetherian
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_94.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_baseField
import Theorems.hex_a8.hex_e1.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_boundary
import Theorems.hex_1e.hex_05.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_dim
import Theorems.hex_de.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_ideal
import Theorems.hex_c3.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_mult
import Theorems.hex_a3.hex_39.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_scheme
import Theorems.hex_c1.hex_dc.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_structureMorphism
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_9a.hex_e3.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_baseField
import Theorems.hex_36.hex_d5.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_boundary
import Theorems.hex_72.hex_c8.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_dim
import Theorems.hex_ef.hex_ea.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_ideal
import Theorems.hex_a0.hex_d6.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_mult
import Theorems.hex_6f.hex_72.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_scheme
import Theorems.hex_01.hex_a1.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_coverTriple_structureMorphism
import Theorems.hex_6a.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_derivedTriple_boundary
import Theorems.hex_4a.hex_5b.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_derivedTriple_mult
import Theorems.hex_14.hex_62.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_derivedTriple_scheme
import Theorems.hex_9a.hex_1d.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_emptyMarkedSeq_length
import Theorems.hex_0f.hex_05.Thm_FunctorialResolution_EmbeddedResolution_MaxContactCoverData_separateBoundary_zero
import Theorems.hex_6d.hex_62.Thm_FunctorialResolution_EmbeddedResolution_MaxContactFunctoriality_maxContactPrincipalization_apply
import Theorems.hex_be.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_baseField
import Theorems.hex_e2.hex_52.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_dim
import Theorems.hex_01.hex_d8.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_ideal
import Theorems.hex_e3.hex_7f.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_mult
import Theorems.hex_62.hex_d2.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_scheme
import Theorems.hex_e8.hex_11.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_structureMorphism
import Theorems.hex_85.hex_13.Thm_FunctorialResolution_EmbeddedResolution_MaximalContactCover_projection_eq
import Theorems.hex_b6.hex_ca.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenterGeometry_hasStrictNormalCrossingsWith_componentUnionIdeal
import Theorems.hex_05.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_depth
import Theorems.hex_ec.hex_6f.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_indices
import Theorems.hex_0b.hex_60.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_order
import Theorems.hex_10.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_centerInvariant_sortedIndices
import Theorems.hex_04.hex_ad.Thm_FunctorialResolution_EmbeddedResolution_MonomialChart_coordIdeal_eq_biSup_singleton
import Theorems.hex_7a.hex_c3.Thm_FunctorialResolution_EmbeddedResolution_MonomialChart_restrictIdeal_biSup_finset
import Theorems.hex_35.hex_20.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_succ
import Theorems.hex_16.hex_ac.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_inputLevelData_zero
import Theorems.hex_82.hex_04.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_maxOrderReduction
import Theorems.hex_d5.hex_52.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationRules_nextLevel_orderReduction
import Theorems.hex_49.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_nontrivialIndex_zero
import Theorems.hex_58.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_center
import Theorems.hex_c2.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_length
import Theorems.hex_fd.hex_47.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_withoutIsoBlowups_schemeAt
import Theorems.hex_7c.hex_e5.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_center
import Theorems.hex_a0.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_ambientBlowupSequence_length
import Theorems.hex_85.hex_0e.Thm_FunctorialResolution_EmbeddedResolution_coe_complOpensOfIsClosed
import Theorems.hex_c2.hex_2b.Thm_FunctorialResolution_EmbeddedResolution_componentUnionIdeal_support_eq_sUnion
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_da.hex_46.Thm_FunctorialResolution_EmbeddedResolution_coverOpens_inl
import Theorems.hex_03.hex_0b.Thm_FunctorialResolution_EmbeddedResolution_coverOpens_inr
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
import Theorems.hex_1f.hex_36.Thm_FunctorialResolution_EmbeddedResolution_eq_of_isBlowupAlongIdealSheaf_of_notMem_support
import Theorems.hex_ab.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_id
import Theorems.hex_a6.hex_fe.Thm_FunctorialResolution_EmbeddedResolution_exists_isOpen_inter_subset_of_maximal
import Theorems.hex_b3.hex_94.Thm_FunctorialResolution_EmbeddedResolution_exists_lift_of_specializes_of_isBlowupAlongIdealSheaf
import Theorems.hex_8c.hex_64.Thm_FunctorialResolution_EmbeddedResolution_idealSheafColon_ideal
import Theorems.hex_1d.hex_1c.Thm_FunctorialResolution_EmbeddedResolution_inStrictNormalCrossingPositionAt_strictTransform_of_mem_support
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_f3.hex_39.Thm_FunctorialResolution_EmbeddedResolution_notMem_support_of_restrictIdeal_eq_top
import Theorems.hex_34.hex_e2.Thm_FunctorialResolution_EmbeddedResolution_not_inter_support_subset_support_of_notMem_coordIdeal
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le
import Theorems.hex_7c.hex_26.Thm_FunctorialResolution_EmbeddedResolution_support_comap_eq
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupChart.restrictToStrictTransform_domain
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.coverTriple_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.derivedTriple_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.derivedTriple_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.derivedTriple_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.emptyMarkedSeq_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactCoverData.separateBoundary_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality.maxContactPrincipalization_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaximalContactCover.projection_eq
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_depth
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_indices
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_order
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.centerInvariant_sortedIndices
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.inputLevelData_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_maxOrderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.PrincipalizationRules.nextLevel_orderReduction
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.nontrivialIndex_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_schemeAt
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.ambientBlowupSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.coe_complOpensOfIsClosed
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coverOpens_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coverOpens_inr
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


section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem getElem_map_strictTransform_append_of_lt {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) (hi : i < L.length)
    (hi' : i < (L.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]).length) :
    (L.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z])[i]'hi'
      = Blowup.strictTransform π Z (L[i]'hi) := by
  have h1 : i < (L.map (Blowup.strictTransform π Z)).length := by
    rw [List.length_map]; exact hi
  exact (List.getElem_append_left h1).trans (List.getElem_map _)
private theorem getElem_length_map_strictTransform_append {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (hi' : L.length < (L.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]).length) :
    (L.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z])[L.length]'hi'
      = Blowup.exceptionalIdeal π Z := by
  simp [List.getElem_append_right]
private theorem mem_support_intersectionIdeal_transformedBoundary_iff_of_notMem {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J : Finset (Fin L.length)) (x' : ↥X') (hx' : π x' ∉ Z.support) :
    x' ∈ (intersectionIdeal (transformedBoundary π Z L) (J.image (strictTransformIndex π Z L))).support ↔
      π x' ∈ (intersectionIdeal L J).support := by
  rw [mem_support_intersectionIdeal_iff, mem_support_intersectionIdeal_iff]
  constructor
  · intro h j hj
    have h1 := h (strictTransformIndex π Z L j) (Finset.mem_image_of_mem _ hj)
    rw [transformedBoundary_get_strictTransformIndex] at h1
    exact (mem_support_strictTransform_iff_of_notMem_support π Z (L.get j) x' hx').mp h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [transformedBoundary_get_strictTransformIndex]
    exact (mem_support_strictTransform_iff_of_notMem_support π Z (L.get j) x' hx').mpr (h j hj)
private theorem genericPoint_notMem_support_exceptionalIdeal
    (T : MarkedIdealWithBoundary.{u}) (Z : T.scheme.IdealSheafData)
    (hsncZ : HasStrictNormalCrossingsWith T.structMap Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    [IsLocallyNoetherian X'] [NoetherianSpace ↥X']
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥X')
    (hC'irr : IsIrreducible C')
    (hC'sub : C' ⊆ (↑(intersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))).support : Set ↥X'))
    (hC'max : ∀ D : Set ↥X', IsIrreducible D → C' ⊆ D →
        D ⊆ (↑(intersectionIdeal (transformedBoundary π Z T.boundary)
          (J.image (strictTransformIndex π Z T.boundary))).support : Set ↥X') → D = C')
    (ξ' : ↥X') (hξ' : IsGenericPoint ξ' C') :
    ξ' ∉ (Blowup.exceptionalIdeal π Z).support := by
  intro hmem
  have hπξ : π ξ' ∈ Z.support := by
    have h0 : ξ' ∈ (↑(Z.comap π).support : Set ↥X') := hmem
    rw [support_comap_eq π Z] at h0
    exact h0
  have hξ'A' : ξ' ∈ (intersectionIdeal (transformedBoundary π Z T.boundary)
      (J.image (strictTransformIndex π Z T.boundary))).support := hC'sub hξ'.mem
  have hpos := inStrictNormalCrossingPositionAt_strictTransform_of_mem_support
    T.structMap π Z T.boundary hπ hsncZ ξ' hπξ
  obtain ⟨U, hξU, m, c, a, hinj, hnone, hsome⟩ := hpos
  have hlen : (T.boundary.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]).length
      = T.boundary.length + 1 := by simp
  have hnlt : T.boundary.length
      < (T.boundary.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]).length := by
    rw [hlen]; exact Nat.lt_succ_self _
  have hBlast :
      (T.boundary.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z])[T.boundary.length]'hnlt
        = Blowup.exceptionalIdeal π Z := getElem_length_map_strictTransform_append π Z T.boundary hnlt
  have hexists : ∃ t : Fin m, a T.boundary.length = some t := by
    cases hh : a T.boundary.length with
    | none =>
        exfalso
        have h0 := hnone T.boundary.length hnlt hh
        rw [hBlast] at h0
        exact notMem_support_of_restrictIdeal_eq_top (Blowup.exceptionalIdeal π Z) U ξ' hξU h0 hmem
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t₀, hat₀⟩ := hexists
  have hexcU : restrictIdeal (Blowup.exceptionalIdeal π Z) U = c.coordIdeal {t₀} := by
    have h0 := hsome T.boundary.length hnlt t₀ hat₀
    rwa [hBlast] at h0
  have hchoice : ∀ j : Fin T.boundary.length, ∃ t : Fin m,
      j ∈ J → (a (j : ℕ) = some t ∧
        restrictIdeal (Blowup.strictTransform π Z (T.boundary.get j)) U = c.coordIdeal {t}) := by
    intro j
    by_cases hj : j ∈ J
    · have hjlt : (j : ℕ)
          < (T.boundary.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]).length := by
        rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
      have hBj : (T.boundary.map (Blowup.strictTransform π Z)
            ++ [Blowup.exceptionalIdeal π Z])[(j : ℕ)]'hjlt
          = Blowup.strictTransform π Z (T.boundary.get j) := by
        rw [List.get_eq_getElem]
        exact getElem_map_strictTransform_append_of_lt π Z T.boundary (j : ℕ) j.isLt hjlt
      have hmemj : ξ' ∈ (Blowup.strictTransform π Z (T.boundary.get j)).support :=
        (mem_support_intersectionIdeal_transformedBoundary_iff T X' π Z J ξ').mp hξ'A' j hj
      cases hh : a (j : ℕ) with
      | none =>
          exfalso
          have h0 := hnone (j : ℕ) hjlt hh
          rw [hBj] at h0
          exact notMem_support_of_restrictIdeal_eq_top _ U ξ' hξU h0 hmemj
      | some t =>
          refine ⟨t, fun _ => ⟨rfl, ?_⟩⟩
          have h0 := hsome (j : ℕ) hjlt t hh
          rwa [hBj] at h0
    · exact ⟨t₀, fun h => absurd h hj⟩
  choose tfun htfun using hchoice
  have ht₀notin : t₀ ∉ J.image tfun := by
    intro hcon
    obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp hcon
    have h1 : a (j : ℕ) = some t₀ := by rw [(htfun j hj).1, hjt]
    have hjlt : (j : ℕ)
        < (T.boundary.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]).length := by
      rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
    have h2 := hinj (j : ℕ) hjlt T.boundary.length hnlt t₀ h1 hat₀
    exact absurd h2 (Nat.ne_of_lt j.isLt)
  have hstep1 : restrictIdeal (intersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))) U
      = ⨆ j' ∈ J.image (strictTransformIndex π Z T.boundary),
          restrictIdeal ((transformedBoundary π Z T.boundary).get j') U := by
    rw [intersectionIdeal_eq_iSup]
    exact MonomialChart.restrictIdeal_biSup_finset U
      (fun j' => (transformedBoundary π Z T.boundary).get j') _
  have hstep2 : (⨆ j' ∈ J.image (strictTransformIndex π Z T.boundary),
          restrictIdeal ((transformedBoundary π Z T.boundary).get j') U)
      = ⨆ j ∈ J, restrictIdeal
          ((transformedBoundary π Z T.boundary).get (strictTransformIndex π Z T.boundary j)) U :=
    Finset.iSup_finset_image
  have hstep3 : (⨆ j ∈ J, restrictIdeal
          ((transformedBoundary π Z T.boundary).get (strictTransformIndex π Z T.boundary j)) U)
      = ⨆ j ∈ J, c.coordIdeal {tfun j} := by
    refine iSup_congr fun j => iSup_congr fun hj => ?_
    rw [transformedBoundary_get_strictTransformIndex]
    exact (htfun j hj).2
  have hstep4 : (⨆ j ∈ J, c.coordIdeal {tfun j}) = c.coordIdeal (J.image tfun) := by
    rw [MonomialChart.coordIdeal_eq_biSup_singleton, Finset.iSup_finset_image]
  have hZU : restrictIdeal (intersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))) U = c.coordIdeal (J.image tfun) :=
    hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  obtain ⟨O, hOopen, hOne, hOsub⟩ := exists_isOpen_inter_subset_of_maximal
    ((↑(intersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))).support : Set ↥X'))
    (Scheme.IdealSheafData.support (intersectionIdeal (transformedBoundary π Z T.boundary)
      (J.image (strictTransformIndex π Z T.boundary)))).isClosed C' hC'irr hC'sub hC'max
  have hξ'O : ξ' ∈ O := by
    obtain ⟨y, hyO, hyA⟩ := hOne
    exact (hξ'.mem_open_set_iff hOopen).mpr ⟨y, hOsub ⟨hyO, hyA⟩, hyO⟩
  obtain ⟨V, hξV, hVle⟩ :=
    AlgebraicGeometry.Scheme.exists_affineOpens_mem_le (X := X') (x := ξ')
      (U := U ⊓ ⟨O, hOopen⟩) ⟨hξU, hξ'O⟩
  have hVU : (V : X'.Opens) ≤ U := le_trans hVle inf_le_left
  have hZV : restrictIdeal (intersectionIdeal (transformedBoundary π Z T.boundary)
        (J.image (strictTransformIndex π Z T.boundary))) (V : X'.Opens)
      = (c.restrict hVU).coordIdeal (J.image tfun) :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hVU c _ _ hZU
  have hEV : restrictIdeal (Blowup.exceptionalIdeal π Z) (V : X'.Opens)
      = (c.restrict hVU).coordIdeal {t₀} :=
    restrictIdeal_eq_restrict_coordIdeal_of_le hVU c _ _ hexcU
  refine not_inter_support_subset_support_of_notMem_coordIdeal (π ≫ T.structMap) V.2
    (c.restrict hVU) _ _ (J.image tfun) t₀ ht₀notin hZV hEV ξ' hξV hξ'A' ?_
  rintro x ⟨hxA, hxV⟩
  have hxmem := hVle hxV
  have hxO : x ∈ O := hxmem.2
  have hCE : C' ⊆ (↑(Blowup.exceptionalIdeal π Z).support : Set ↥X') :=
    (hξ'.mem_closed_set_iff
      (Scheme.IdealSheafData.support (Blowup.exceptionalIdeal π Z)).isClosed).mp hmem
  exact hCE (hOsub ⟨hxO, hxA⟩)
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution :
    ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ intersectionComponents T.boundary J₀,
          ∀ (hop : IsOpen (⇑(intersectionIdeal T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞)) (X' : Scheme.{u})
            (π : X' ⟶ T.scheme),
            Blowup.IsBlowupAlongIdealSheaf π (componentUnionIdeal T.boundary J₀ 𝒞 hop) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ intersectionComponents
                      (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary)
                      (Finset.image
                        (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary) J),
                  ∀ ξ' : ↥X', IsGenericPoint ξ' C' →
                    ξ' ∉ (Blowup.exceptionalIdeal π (componentUnionIdeal T.boundary J₀ 𝒞 hop)).support ∧
                      ∃ C ∈ intersectionComponents T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              (↑(Blowup.exceptionalIdeal π
                                  (componentUnionIdeal T.boundary J₀ 𝒞 hop)).support : Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π ξ' = ξ := by
  intro T hT J₀ 𝒞 h𝒞 hop X' π hπ J C' hC' ξ' hξ'
  have : IsNoetherian T.scheme := hT.isNoetherian
  have : IsNoetherian X' := isNoetherian_of_isBlowupAlongIdealSheaf hπ
  have : IsLocallyNoetherian X' := inferInstance
  have : NoetherianSpace ↥X' := inferInstance
  obtain ⟨hC'irr, hC'sub, hC'max⟩ := hC'
  have hsncZ : HasStrictNormalCrossingsWith T.structMap (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary :=
    MonomialCenterGeometry.hasStrictNormalCrossingsWith_componentUnionIdeal T hT J₀ 𝒞 h𝒞 hop
  have hξ'E : ξ' ∉ (Blowup.exceptionalIdeal π (componentUnionIdeal T.boundary J₀ 𝒞 hop)).support :=
    genericPoint_notMem_support_exceptionalIdeal T _ hsncZ X' π hπ J C' hC'irr hC'sub hC'max ξ' hξ'
  have hπξ' : π ξ' ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hop).support := by
    intro hcon
    apply hξ'E
    have h0 : ξ' ∈ (↑((componentUnionIdeal T.boundary J₀ 𝒞 hop).comap π).support : Set ↥X') := by
      rw [support_comap_eq]
      exact hcon
    exact h0
  have hξ'A' : ξ' ∈ (intersectionIdeal
      (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary)
      (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary))).support :=
    hC'sub hξ'.mem
  have hξA : π ξ' ∈ (intersectionIdeal T.boundary J).support :=
    (mem_support_intersectionIdeal_transformedBoundary_iff_of_notMem π _ T.boundary J ξ' hπξ').mp hξ'A'
  have hAclosed : IsClosed ((intersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    (Scheme.IdealSheafData.support (intersectionIdeal T.boundary J)).isClosed
  have hCsubA : closure ({π ξ'} : Set ↥T.scheme)
      ⊆ ((intersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr hξA) hAclosed
  have hmax : ∀ D : Set ↥T.scheme, IsIrreducible D → closure ({π ξ'} : Set ↥T.scheme) ⊆ D →
      D ⊆ ((intersectionIdeal T.boundary J).support : Set ↥T.scheme) →
      D = closure ({π ξ'} : Set ↥T.scheme) := by
    intro D hDirr hCsubD hDsubA
    obtain ⟨η, hηspec⟩ : ∃ η : ↥T.scheme, IsGenericPoint η (closure D) :=
      QuasiSober.sober (IsIrreducible.closure hDirr) isClosed_closure
    have hπξ'D : π ξ' ∈ closure D :=
      subset_closure (hCsubD (subset_closure (Set.mem_singleton _)))
    have hηnotZ : η ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hop).support := by
      intro hcon
      apply hπξ'
      have h1 : closure D
          ⊆ (↑(componentUnionIdeal T.boundary J₀ 𝒞 hop).support : Set ↥T.scheme) := by
        rw [← hηspec]
        exact closure_minimal (Set.singleton_subset_iff.mpr hcon)
          (Scheme.IdealSheafData.support (componentUnionIdeal T.boundary J₀ 𝒞 hop)).isClosed
      exact h1 hπξ'D
    have hs : π ξ' ∈ closure ({η} : Set ↥T.scheme) := by
      rw [hηspec]; exact hπξ'D
    obtain ⟨x, hxη, hξ'x⟩ := exists_lift_of_specializes_of_isBlowupAlongIdealSheaf π
      (componentUnionIdeal T.boundary J₀ 𝒞 hop) hπ η hηnotZ ξ' hπξ' hs
    have hxnotZ : π x ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hop).support := by
      rw [hxη]; exact hηnotZ
    have hxA' : x ∈ (intersectionIdeal
        (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary)
        (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary))).support := by
      refine (mem_support_intersectionIdeal_transformedBoundary_iff_of_notMem π _ T.boundary J x hxnotZ).mpr ?_
      have h1 : π x ∈ closure D := by
        rw [hxη]; exact hηspec.mem
      exact (closure_minimal hDsubA hAclosed) h1
    have hclxsub : closure ({x} : Set ↥X') ⊆ (↑(intersectionIdeal
        (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary)
        (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary))).support
          : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxA')
        (Scheme.IdealSheafData.support (intersectionIdeal
          (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary)
          (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hop) T.boundary)))).isClosed
    have hC'sub_x : C' ⊆ closure ({x} : Set ↥X') :=
      (hξ'.mem_closed_set_iff isClosed_closure).mp hξ'x
    have hclx : closure ({x} : Set ↥X') = C' :=
      hC'max _ (IsIrreducible.closure isIrreducible_singleton) hC'sub_x hclxsub
    have hxC' : x ∈ C' := by
      rw [← hclx]; exact subset_closure (Set.mem_singleton x)
    have hxclξ' : x ∈ closure ({ξ'} : Set ↥X') := by
      rw [hξ'.def]
      exact hxC'
    have hπxcl : π x ∈ closure ({π ξ'} : Set ↥T.scheme) := by
      have hsub : closure ({ξ'} : Set ↥X')
          ⊆ ⇑π.base ⁻¹' closure ({π ξ'} : Set ↥T.scheme) := by
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) ?_
        · exact subset_closure (Set.mem_singleton _)
        · exact isClosed_closure.preimage π.base.hom.continuous
      exact hsub hxclξ'
    refine Set.Subset.antisymm ?_ hCsubD
    have h2 : closure D ⊆ closure ({π ξ'} : Set ↥T.scheme) := by
      rw [← hηspec]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      rw [← hxη]; exact hπxcl
    exact fun z hz => h2 (subset_closure hz)
  have hCcomp : closure ({π ξ'} : Set ↥T.scheme) ∈ intersectionComponents T.boundary J :=
    ⟨IsIrreducible.closure isIrreducible_singleton, hCsubA, hmax⟩
  have hCnot : closure ({π ξ'} : Set ↥T.scheme) ∉ 𝒞 := by
    intro hcon
    apply hπξ'
    have h1 : π ξ' ∈ ⋃₀ 𝒞 := ⟨_, hcon, subset_closure (Set.mem_singleton _)⟩
    rw [← componentUnionIdeal_support_eq_sUnion T hT J₀ 𝒞 h𝒞 hop] at h1
    exact h1
  have hCeq : C' = closure ((⇑π ⁻¹' closure ({π ξ'} : Set ↥T.scheme)) \
      (↑(Blowup.exceptionalIdeal π (componentUnionIdeal T.boundary J₀ 𝒞 hop)).support : Set ↥X')) := by
    apply Set.Subset.antisymm
    · rw [← hξ'.def]
      refine closure_mono (Set.singleton_subset_iff.mpr ?_)
      exact ⟨subset_closure (Set.mem_singleton _), hξ'E⟩
    · refine closure_minimal ?_ ?_
      · rintro x ⟨hx1, hx2⟩
        have hxnotZ : π x ∉ (componentUnionIdeal T.boundary J₀ 𝒞 hop).support := by
          intro hcon
          apply hx2
          have h0 : x ∈ (↑((componentUnionIdeal T.boundary J₀ 𝒞 hop).comap π).support
              : Set ↥X') := by
            rw [support_comap_eq]
            exact hcon
          exact h0
        obtain ⟨x₀, hx₀, hxx₀⟩ := exists_lift_of_specializes_of_isBlowupAlongIdealSheaf π
          (componentUnionIdeal T.boundary J₀ 𝒞 hop) hπ (π ξ') hπξ' x hxnotZ hx1
        have hx₀eq : x₀ = ξ' :=
          eq_of_isBlowupAlongIdealSheaf_of_notMem_support π (componentUnionIdeal T.boundary J₀ 𝒞 hop) hπ x₀ ξ'
            (by rw [hx₀]; exact hπξ') hπξ' hx₀
        rw [hx₀eq] at hxx₀
        rw [← hξ'.def]
        exact hxx₀
      · rw [← hξ'.def]
        exact isClosed_closure
  refine ⟨hξ'E, closure ({π ξ'} : Set ↥T.scheme), hCcomp, hCnot, hCeq, ?_⟩
  intro ξ hgen
  have h0 : IsGenericPoint (π ξ') (closure ({π ξ'} : Set ↥T.scheme)) := rfl
  exact IsGenericPoint.eq h0 hgen
end FunctorialResolution.EmbeddedResolution
