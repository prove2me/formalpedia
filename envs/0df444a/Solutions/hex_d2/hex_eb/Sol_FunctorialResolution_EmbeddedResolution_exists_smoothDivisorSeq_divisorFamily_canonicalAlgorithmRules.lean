-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_smoothDivisorSeq_divisorFamily_canonicalAlgorithmRules
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:28:39.010142+00:00
-- url     : https://prove2.me/submissions/861fd93c-d9cc-4a29-8857-69a03bc65904

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_7f.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Schemes_SchemeMorphismProperties
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
import Definitions.hex_21.hex_38.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificateMonotone
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_fe.hex_ca.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorFamilyCenters
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a2.hex_53.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LowerBoundaryData
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_38.hex_d9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_AmbientEmbedding
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_48.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IrreducibleComponentsAlongSequence
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_30.hex_57.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_PushedBlowupSequence
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_98.hex_e1.Thm_FunctorialResolution_Blowup_comap_map_of_isClosedImmersion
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
import Theorems.hex_f1.hex_53.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_ambientBlowupSeq_center_eq_imageIdealSheaf
import Theorems.hex_21.hex_68.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_ambientBlowupSeq_length
import Theorems.hex_a0.hex_92.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_divisorReductionSeq_eq_ambientBlowupSeq_or_prepend
import Theorems.hex_f0.hex_59.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_divisorReductionSeq_eq_empty_of_orderAtLeastLocus_eq_empty
import Theorems.hex_19.hex_24.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isClosedImmersion_embeddingIntoAmbient
import Theorems.hex_92.hex_6b.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isNoetherian_scheme_of_isAdmissible
import Theorems.hex_f8.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_lowerBoundaryWithoutBlowup_eq
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_b7.hex_69.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inl
import Theorems.hex_65.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_algebraMap_X_inr
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_e6.hex_eb.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inl
import Theorems.hex_3b.hex_07.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_coord_inr
import Theorems.hex_fb.hex_5d.Thm_FunctorialResolution_EmbeddedResolution_IdealBlowupSequence_lastIdeal_eq
import Theorems.hex_fc.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_length
import Theorems.hex_da.hex_43.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toBlowupSequenceData
import Theorems.hex_a9.hex_17.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_append_toMarkedSequence_length
import Theorems.hex_18.hex_06.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_length
import Theorems.hex_22.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_ofSingleBlowup_schemeAt_succ
import Theorems.hex_45.hex_18.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_toMarkedSequence_blowupMorphism
import Theorems.hex_3a.hex_dd.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_refl
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_94.hex_0a.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_isResolution_iff
import Theorems.hex_0d.hex_78.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_lastIdeal_eq
import Theorems.hex_ef.hex_f3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_nonzeroOnComponents_ideal_of_isAdmissible
import Theorems.hex_61.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_lastIdeal
import Theorems.hex_06.hex_d3.Thm_FunctorialResolution_EmbeddedResolution_MarkedSequenceOfBlowups_toMarkedSequence_toSequenceOfBlowups
import Theorems.hex_be.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_baseField
import Theorems.hex_e2.hex_52.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_dim
import Theorems.hex_01.hex_d8.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_ideal
import Theorems.hex_e3.hex_7f.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_mult
import Theorems.hex_62.hex_d2.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_scheme
import Theorems.hex_e8.hex_11.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_structureMorphism
import Theorems.hex_1b.hex_99.Thm_FunctorialResolution_EmbeddedResolution_OrderCertificate_comap_iso_of_eq_iso_hom_comp
import Theorems.hex_37.hex_03.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationCertificate_comap_iso_of_eq_iso_hom_comp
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
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_ee.hex_1e.Thm_FunctorialResolution_EmbeddedResolution_divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_effectiveCartierSupportContainsNoComponent
import Theorems.hex_24.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_boundary
import Theorems.hex_65.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_center
import Theorems.hex_13.hex_97.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_ideal
import Theorems.hex_cf.hex_c4.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_length
import Theorems.hex_a4.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_projectionToBase
import Theorems.hex_7f.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_schemeAt
import Theorems.hex_91.hex_62.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toBlowupSequenceData_eq
import Theorems.hex_1c.hex_49.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedBlowupSequenceData_toMarkedSequence_length
import Theorems.hex_c5.hex_3d.Thm_FunctorialResolution_EmbeddedResolution_emptyMarkedSequenceOfBlowups_length
import Theorems.hex_ab.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_id
import Theorems.hex_58.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_intersectionIdeal_eq_iSup
import Theorems.hex_3e.hex_95.Thm_FunctorialResolution_EmbeddedResolution_kerSubschemeIso_hom_comp
import Theorems.hex_02.hex_cf.Thm_FunctorialResolution_EmbeddedResolution_ker_embeddingIntoAmbientBlowupSequence_succ
import Theorems.hex_32.hex_4d.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_baseField
import Theorems.hex_8a.hex_f9.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_boundary
import Theorems.hex_08.hex_60.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_dim
import Theorems.hex_6d.hex_7f.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_ideal
import Theorems.hex_3d.hex_e9.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_mult
import Theorems.hex_a6.hex_f0.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_scheme
import Theorems.hex_1e.hex_2a.Thm_FunctorialResolution_EmbeddedResolution_markedTripleOrderOne_structureMorphism
import Theorems.hex_ca.hex_55.Thm_FunctorialResolution_EmbeddedResolution_maxContactIdeal_eq_derivIdealSheafIterate
import Theorems.hex_4f.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_nonzeroOnComponents_comap_iso_hom
import Theorems.hex_c1.hex_64.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_comap_iso_hom_eq_preimage
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
import Theorems.hex_96.hex_07.Thm_FunctorialResolution_EmbeddedResolution_principalizationCertificate_mono_of_subset
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.DivisorReduction.lowerBoundaryWithoutBlowup_eq
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_X_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toBlowupSequenceData
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.append_toMarkedSequence_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_schemeAt_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_lastIdeal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedSequenceOfBlowups.toMarkedSequence_toSequenceOfBlowups
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.MaxContactReduction.dropTrivialBoundary_structureMorphism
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
attribute [local simp] FunctorialResolution.EmbeddedResolution.intersectionIdeal_eq_iSup
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_baseField
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_boundary
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_mult
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_scheme
attribute [local simp] FunctorialResolution.EmbeddedResolution.markedTripleOrderOne_structureMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate
attribute [local simp] FunctorialResolution.EmbeddedResolution.preimageOpensIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace DivisorReduction
end DivisorReduction
private theorem divisorReductionShape_of_strictTransforms {T : MarkedIdealWithBoundary.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.SequenceOfBlowups) (len : ℕ) (D : (t : ℕ) → (S.schemeAt t).IdealSheafData) (hlen : S.length = len)
    (h1 : ∀ t ≤ len, IsSmoothDivisor (S.projectionToSpec t) (D t))
    (h2 : D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3 : ∀ t < len, ((S.center t).support : Set ↥(S.schemeAt t)) ⊆ ((D t).support : Set ↥(S.schemeAt t)))
    (h5 : ∀ t < len, D (t + 1) = Blowup.strictTransform (S.transitionMapSucc t) (S.center t) (D t))
    (h6 : orderAtLeastLocus (S.ideal len) T.mult ∩ ((D len).support : Set ↥(S.schemeAt len)) = ∅)
    (h7 : ∀ t < len, ∃ J : (D t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.otherBoundaryLocus j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        PrincipalizationCertificate (D t).subscheme ((D t).subschemeι ≫ S.projectionToSpec t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.otherBoundaryLocus j t)
          ((S.center t).comap (D t).subschemeι)) :
    HasSmoothDivisorTransforms T j hj S := by
  subst hlen
  refine ⟨D, false, h1, h2, h3, fun hbb => Bool.noConfusion hbb, fun t ht _ => h5 t ht, ?_,
    fun t ht _ => h7 t ht⟩
  rw [MarkedSequenceOfBlowups.lastIdeal_eq]
  exact h6
private theorem divisorReductionShape_of_pullback_then_strictTransforms {T : MarkedIdealWithBoundary.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.SequenceOfBlowups) (len : ℕ) (hlen : S.length = len + 1)
    (D0 : (S.schemeAt 0).IdealSheafData) (Dd : (t : ℕ) → (S.schemeAt (t + 1)).IdealSheafData)
    (h1a : IsSmoothDivisor (S.projectionToSpec 0) D0)
    (h1b : ∀ t ≤ len, IsSmoothDivisor (S.projectionToSpec (t + 1)) (Dd t))
    (h2 : D0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3a : ((S.center 0).support : Set ↥(S.schemeAt 0)) ⊆ (D0.support : Set ↥(S.schemeAt 0)))
    (h3b : ∀ t < len, ((S.center (t + 1)).support : Set ↥(S.schemeAt (t + 1))) ⊆
        ((Dd t).support : Set ↥(S.schemeAt (t + 1))))
    (h4 : IsOpen (⇑D0.subschemeι ⁻¹' ((S.center 0).support : Set ↥(S.schemeAt 0))))
    (h4' : Dd 0 = D0.comap (S.transitionMapSucc 0))
    (h5 : ∀ t < len, Dd (t + 1) =
        Blowup.strictTransform (S.transitionMapSucc (t + 1)) (S.center (t + 1)) (Dd t))
    (h6 : orderAtLeastLocus (S.ideal (len + 1)) T.mult ∩
        ((Dd len).support : Set ↥(S.schemeAt (len + 1))) = ∅)
    (h7 : ∀ t < len, ∃ J : (Dd t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(Dd t).subscheme,
            (Dd t).subschemeι x ∉ S.otherBoundaryLocus j (t + 1) →
              ∃ V : (Dd t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal (t + 1)).comap (Dd t).subschemeι).comap V.ι) ∧
        PrincipalizationCertificate (Dd t).subscheme ((Dd t).subschemeι ≫ S.projectionToSpec (t + 1)) J T.mult
          (⇑(Dd t).subschemeι ⁻¹' S.otherBoundaryLocus j (t + 1))
          ((S.center (t + 1)).comap (Dd t).subschemeι)) :
    HasSmoothDivisorTransforms T j hj S := by
  refine ⟨fun t => Nat.rec (motive := fun t => (S.schemeAt t).IdealSheafData) D0
      (fun t' _ => Dd t') t, true, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t) ht
    · exact h1a
    · rw [hlen] at ht
      exact h1b t (by omega)
  · rintro (_ | t) ht
    · exact h3a
    · rw [hlen] at ht
      exact h3b t (by omega)
  · intro _
    refine ⟨?_, h4, h4'⟩
    rw [hlen]
    exact Nat.succ_pos len
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h5 t (by omega)
  · rw [MarkedSequenceOfBlowups.lastIdeal_eq, hlen]
    exact h6
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h7 t (by omega)
private theorem comap_imageIdealSheaf_eq_self_of_isClosedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] (I : X.IdealSheafData) :
    (imageIdealSheaf f I).comap f = I :=
  Blowup.comap_map_of_isClosedImmersion f I
private theorem orderAtLeastLocus_comap_iso_eq_empty {X Y : Scheme.{u}} (e : X ≅ Y)
    (I : Y.IdealSheafData) (m : ℕ) (h : orderAtLeastLocus I m = (∅ : Set ↥Y)) :
    orderAtLeastLocus (I.comap e.hom) m = (∅ : Set ↥X) := by
  rw [orderAtLeastLocus_comap_iso_hom_eq_preimage, h, Set.preimage_empty]
private theorem exists_principalizationCertificate_ker_of_isClosedImmersion {k : Type u} [Field k]
    {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
    (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
    (I Z : X.IdealSheafData) (m : ℕ) (Mem : Set ↥X) (MemY : Set ↥Y)
    (IY ZY : Y.IdealSheafData)
    (hp : pX = f ≫ pY)
    (hMem : Mem ⊆ ⇑f ⁻¹' MemY)
    (hIY : IY.comap f = I)
    (hZY : ZY = imageIdealSheaf f Z)
    (hnz : NonzeroOnComponents I)
    (hcert : PrincipalizationCertificate X pX I m Mem Z) :
    ∃ J : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.IdealSheafData,
      NonzeroOnComponents J ∧
      (∀ x : ↥(AlgebraicGeometry.Scheme.Hom.ker f).subscheme,
          (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x ∉ MemY →
            ∃ V : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens, x ∈ V ∧
              J.comap V.ι =
                (IY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι).comap V.ι) ∧
      PrincipalizationCertificate (AlgebraicGeometry.Scheme.Hom.ker f).subscheme
        ((AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ pY) J m
        (⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' MemY)
        (ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι) := by
  have hpe : (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ pY =
      (kerSubschemeIso f).hom ≫ pX := by
    rw [hp, ← Category.assoc, kerSubschemeIso_hom_comp]
  have hid : I.comap (kerSubschemeIso f).hom =
      IY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι := by
    rw [← hIY, ← kerSubschemeIso_hom_comp f, Scheme.IdealSheafData.comap_comp]
  refine ⟨I.comap (kerSubschemeIso f).hom,
    nonzeroOnComponents_comap_iso_hom (kerSubschemeIso f) I hnz, ?_, ?_⟩
  · intro x _
    refine ⟨⊤, trivial, ?_⟩
    exact congrArg
      (fun J => J.comap (⊤ : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens).ι) hid
  · have hcert1 := PrincipalizationCertificate.comap_iso_of_eq_iso_hom_comp (kerSubschemeIso f) hpe hcert
    have hsub : ⇑(kerSubschemeIso f).hom ⁻¹' Mem ⊆
        ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' MemY := by
      intro x hx
      rw [Set.mem_preimage] at hx
      have h2 := hMem hx
      rw [Set.mem_preimage] at h2
      have hb0 : ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x
          = ⇑f (⇑(kerSubschemeIso f).hom x) := by
        rw [← kerSubschemeIso_hom_comp f]
        simp
      rw [Set.mem_preimage, hb0]
      exact h2
    have hZe : ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι
        = Z.comap (kerSubschemeIso f).hom := by
      rw [hZY, ← kerSubschemeIso_hom_comp f, Scheme.IdealSheafData.comap_comp,
        comap_imageIdealSheaf_eq_self_of_isClosedImmersion f Z]
    rw [hZe]
    exact principalizationCertificate_mono_of_subset hsub hcert1
private theorem divisorReductionShape_of_orderAtLeastLocus_empty {T : MarkedIdealWithBoundary.{u}} (j : ℕ)
    (hj : j < T.boundary.length) (S : T.SequenceOfBlowups) (hlen : S.length = 0)
    (hsm : IsSmoothDivisor (S.projectionToSpec 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom))
    (hcs : orderAtLeastLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    HasSmoothDivisorTransforms T j hj S := by
  refine divisorReductionShape_of_strictTransforms j hj S 0
    (fun t => Nat.rec (motive := fun t => (S.schemeAt t).IdealSheafData)
      ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom) (fun _ _ => ⊤) t) hlen ?_ rfl ?_ ?_ ?_ ?_
  · intro t ht
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact hsm
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · have hz : orderAtLeastLocus (S.ideal 0) T.mult = (∅ : Set ↥(S.schemeAt 0)) := by
      rw [MarkedSequenceOfBlowups.ideal_zero]
      exact orderAtLeastLocus_comap_iso_eq_empty S.isoZero T.ideal T.mult hcs
    rw [hz, Set.empty_inter]
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
private theorem ker_embeddingIntoAmbient_succ_eq_strictTransform (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData)
    (s : (DivisorReduction.restrictToBoundaryDivisor T j hj I₀ E₀).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Scheme.Hom.ker
        (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj I₀ E₀ s hpr
          (t + 1)) =
      Blowup.strictTransform
        ((DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj I₀ E₀ s hpr).map t)
        ((DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj I₀ E₀ s hpr).center t)
        (AlgebraicGeometry.Scheme.Hom.ker
          (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj I₀ E₀ s hpr
            t)) := by
  have hlt : t < (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.length := by
    rw [show (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.length = s.length from
      MarkedBlowupSequenceData.ofMarkedSequence_length s]
    exact ht
  exact ker_embeddingIntoAmbientBlowupSequence_succ (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres blowupPreservesNoetherian hpr t hlt
private theorem length_ambientMarkedSeq (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) :
    (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmk).length =
      s.length :=
  DivisorReduction.ambientBlowupSeq_length hres blowupPreservesNoetherian T j hj
    (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr
private theorem isSmoothDivisor_ambientMarkedSeq (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissible)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorReduction.containedComponentsIdeal T j hj = ⊤)
    (hvl : (DivisorReduction.restrictToDivisor T j hj).IsAdmissible)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      IsSmoothDivisor
        ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmk).projectionToSpec t)
        (divisorIdealWithoutBlowup hres T j hj s hpr hmk t) :=
  hshape.isSmoothDivisor_ker_top T hV hO hD j hj htop hvl s hpr hmk
private theorem divisorTransform_zero_eq_comap_isoObjZero (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) :
    divisorIdealWithoutBlowup hres T j hj s hpr hmk 0 =
      (T.boundary.get ⟨j, hj⟩).comap
        (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
          hmk).isoZero.hom :=
  hshape.ker_pushedEmb_zero_top T j hj s hpr hmk
private theorem center_ambientMarkedSeq_eq_imageIdealSheaf (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmk).center t =
      imageIdealSheaf (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t)
        (s.center t) :=
  DivisorReduction.ambientBlowupSeq_center_eq_imageIdealSheaf hres blowupPreservesNoetherian
    T j hj (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t
private theorem support_center_ambientBlowupSeq_subset (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    (((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
          hmk).center t).support :
        Set ↥((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
          hmk).schemeAt t)) ⊆
      ((divisorIdealWithoutBlowup hres T j hj s hpr hmk t).support :
        Set ↥((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
          hmk).schemeAt t)) := by
  have := DivisorReduction.isClosedImmersion_embeddingIntoAmbient hres
    blowupPreservesNoetherian T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
    (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t
  rw [center_ambientMarkedSeq_eq_imageIdealSheaf hres T j hj s hpr hmk t]
  exact hshape.support_imageIdeal_subset_ker _ _
    (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t) (s.center t)
private theorem divisorTransform_succ_eq_strictTransform (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      divisorIdealWithoutBlowup hres T j hj s hpr hmk (t + 1) =
        Blowup.strictTransform
          (((DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s
                hpr).toMarkedBlowupSequenceData T.structMap T.ideal T.mult T.boundary
              hmk).toMarkedSequenceOfBlowups.transitionMapSucc t)
          (((DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s
                hpr).toMarkedBlowupSequenceData T.structMap T.ideal T.mult T.boundary
              hmk).toMarkedSequenceOfBlowups.center t)
          (divisorIdealWithoutBlowup hres T j hj s hpr hmk t) := by
  intro t ht
  rw [MarkedBlowupSequenceData.toMarkedSequence_blowupMorphism, MarkedBlowupSequenceData.toMarkedSequence_center]
  exact ker_embeddingIntoAmbient_succ_eq_strictTransform hres T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
    (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t ht
private theorem orderAtLeastLocus_inter_divisorTransform_eq_empty
    (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissible)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorReduction.containedComponentsIdeal T j hj = ⊤)
    (hvl : (DivisorReduction.restrictToDivisor T j hj).IsAdmissible)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary)
    (hfin : orderAtLeastLocus (s.ideal s.length) T.mult = ∅) :
    orderAtLeastLocus
        ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmk).ideal
          s.length) T.mult ∩
      ((divisorIdealWithoutBlowup hres T j hj s hpr hmk s.length).support :
        Set ↥((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
          hmk).schemeAt s.length)) = ∅ :=
  hfacts.coSupport_inter_ker_eq_empty_top T hV hO hD j hj htop hvl s hpr hfin
private theorem exists_nonzeroOnComponents_certificate_ambientMarkedSeq (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissible)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorReduction.containedComponentsIdeal T j hj = ⊤)
    (hvl : (DivisorReduction.restrictToDivisor T j hj).IsAdmissible)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincipalizationCertificate (s.schemeAt t) (s.projectionToSpec t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (divisorIdealWithoutBlowup hres T j hj s hpr hmk t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(divisorIdealWithoutBlowup hres T j hj s hpr hmk t).subscheme,
            (divisorIdealWithoutBlowup hres T j hj s hpr hmk t).subschemeι x ∉
                (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
                  hmk).otherBoundaryLocus j t →
              ∃ V : (divisorIdealWithoutBlowup hres T j hj s hpr hmk t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
                      hmk).ideal t).comap
                    (divisorIdealWithoutBlowup hres T j hj s hpr hmk t).subschemeι).comap V.ι) ∧
        PrincipalizationCertificate (divisorIdealWithoutBlowup hres T j hj s hpr hmk t).subscheme
          ((divisorIdealWithoutBlowup hres T j hj s hpr hmk t).subschemeι ≫
            (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
              hmk).projectionToSpec t) J T.mult
          (⇑(divisorIdealWithoutBlowup hres T j hj s hpr hmk t).subschemeι ⁻¹'
            (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
              hmk).otherBoundaryLocus j t)
          (((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
            hmk).center t).comap (divisorIdealWithoutBlowup hres T j hj s hpr hmk t).subschemeι) := by
  intro t ht
  have := DivisorReduction.isClosedImmersion_embeddingIntoAmbient hres
    blowupPreservesNoetherian T j hj (DivisorReduction.lowerIdealWithoutBlowup T)
    (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t
  exact exists_principalizationCertificate_ker_of_isClosedImmersion
    (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr t)
    (s.projectionToSpec t)
    ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmk).projectionToSpec t)
    (s.ideal t) (s.center t) T.mult (s.boundaryLocus t)
    ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr
      hmk).otherBoundaryLocus j t)
    ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmk).ideal t)
    ((DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmk).center t)
    (hshape.compositeMap_eq_restrictedEmptyCenter T j hj s hpr hmk t)
    (hshape.boundaryLocus_subset_top T j hj s hpr hmk t ht)
    (hfacts.comap_ctrlIdeal_top T hV hO hD j hj htop hvl s hpr t (le_of_lt ht))
    (center_ambientMarkedSeq_eq_imageIdealSheaf hres T j hj s hpr hmk t)
    (MarkedSequenceOfBlowups.nonzeroOnComponents_ideal_of_isAdmissible effectiveCartierSupportContainsNoComponent hvl s t (le_of_lt ht))
    (hcert t ht)
private theorem divisorReductionShape_ambientBlowupSeq (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissible)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : DivisorReduction.containedComponentsIdeal T j hj = ⊤)
    (hvl : (DivisorReduction.restrictToDivisor T j hj).IsAdmissible)
    (s : (DivisorReduction.restrictToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T) s hpr).IsMarked
          T.structMap T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincipalizationCertificate (s.schemeAt t) (s.projectionToSpec t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t))
    (hfin : orderAtLeastLocus (s.ideal s.length) T.mult = ∅) :
    HasSmoothDivisorTransforms T j hj
      (DivisorReduction.pushedMarkedSeq hres blowupPreservesNoetherian T j hj s hpr hmk) :=
  divisorReductionShape_of_strictTransforms j hj _ s.length (divisorIdealWithoutBlowup hres T j hj s hpr hmk)
    (length_ambientMarkedSeq hres T j hj s hpr hmk)
    (isSmoothDivisor_ambientMarkedSeq hres hshape T hV hO hD j hj htop hvl s hpr hmk)
    (divisorTransform_zero_eq_comap_isoObjZero hres hshape T j hj s hpr hmk)
    (fun t _ => support_center_ambientBlowupSeq_subset hres hshape T j hj s hpr hmk t)
    (divisorTransform_succ_eq_strictTransform hres T j hj s hpr hmk)
    (orderAtLeastLocus_inter_divisorTransform_eq_empty hres hfacts T hV hO hD j hj htop hvl s hpr hmk hfin)
    (exists_nonzeroOnComponents_certificate_ambientMarkedSeq hres hfacts hshape T hV hO hD j hj htop hvl s hpr hmk hcert)
private theorem length_prependedAmbientSeq (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmk).length =
      s.length + 1 :=
  congrArg (fun m => m + 1)
    (DivisorReduction.ambientBlowupSeq_length hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)
private theorem isoObjZero_prependedAmbientSeq_eq_refl (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmk).isoZero =
      Iso.refl T.scheme :=
  BlowupSequenceData.prepend_isoObjZero (DivisorReduction.containedComponentsIdeal T j hj) hb
    (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)
private theorem center_prependedAmbientSeq_zero (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmk).center 0 =
      DivisorReduction.containedComponentsIdeal T j hj :=
  BlowupSequenceData.prepend_center_zero (DivisorReduction.containedComponentsIdeal T j hj) hb
    (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)
private theorem comap_boundary_isoObjZero_prependedAmbientSeq (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    (T.boundary.get ⟨j, hj⟩).comap
        (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
  (congrArg (fun e => (T.boundary.get ⟨j, hj⟩).comap (Iso.hom e))
      (isoObjZero_prependedAmbientSeq_eq_refl hres T j hj hb s hpr hmk)).trans
    (Scheme.IdealSheafData.comap_id _)
private theorem support_center_zero_prependedAmbientBlowupSeq_subset (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissible)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    (((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).center 0).support :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).schemeAt 0)) ⊆
      ((((T.boundary.get ⟨j, hj⟩).comap
          (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
            hmk).isoZero.hom).support) :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).schemeAt 0)) := by
  rw [center_prependedAmbientSeq_zero hres T j hj hb s hpr hmk,
    comap_boundary_isoObjZero_prependedAmbientSeq hres T j hj hb s hpr hmk]
  exact hshape.support_preIdeal_subset_boundary T hV j hj
private theorem isOpen_preimage_support_center_zero_prependedAmbientSeq
    (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissible)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    IsOpen (⇑((T.boundary.get ⟨j, hj⟩).comap
        (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).isoZero.hom).subschemeι ⁻¹'
      ((((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).center 0).support) :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).schemeAt 0))) := by
  rw [center_prependedAmbientSeq_zero hres T j hj hb s hpr hmk,
    comap_boundary_isoObjZero_prependedAmbientSeq hres T j hj hb s hpr hmk]
  exact hshape.isOpen_preimage_preIdeal T hV j hj
private theorem center_prependedAmbientSeq_succ_eq_imageIdealSheaf (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
        hmk).center (t + 1) =
      imageIdealSheaf (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
        (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t)
        (s.center t) :=
  DivisorReduction.ambientBlowupSeq_center_eq_imageIdealSheaf hres blowupPreservesNoetherian
    T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t
private theorem support_center_succ_prependedAmbientBlowupSeq_subset (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) (t : ℕ) :
    (((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).center (t + 1)).support :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).schemeAt (t + 1))) ⊆
      ((divisorIdealAfterBlowup hres T j hj hb s hpr hmk t).support :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).schemeAt (t + 1))) := by
  have := DivisorReduction.isClosedImmersion_embeddingIntoAmbient hres
    blowupPreservesNoetherian T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
    (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t
  rw [center_prependedAmbientSeq_succ_eq_imageIdealSheaf hres T j hj hb s hpr hmk t]
  exact hshape.support_imageIdeal_subset_ker _ _
    (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t)
    (s.center t)
private theorem ker_embeddingIntoAmbient_succ_eq_strictTransform_prepend (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent) :
    ∀ t < s.length,
      AlgebraicGeometry.Scheme.Hom.ker
          (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
            (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr
            (t + 1)) =
        Blowup.strictTransform
          ((BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
              (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                (DivisorReduction.lowerIdealAfterBlowup T j hj)
                (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).map (t + 1))
          ((BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
              (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                (DivisorReduction.lowerIdealAfterBlowup T j hj)
                (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).center (t + 1))
          (AlgebraicGeometry.Scheme.Hom.ker
            (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
              (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr
              t)) := by
  intro t ht
  rw [BlowupSequenceData.prepend_blowupMorphism_succ, BlowupSequenceData.prepend_center_succ]
  exact ker_embeddingIntoAmbient_succ_eq_strictTransform hres T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
    (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t ht
private theorem prependedDivisorTransform_succ_eq_strictTransform (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (T : MarkedIdealWithBoundary.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      divisorIdealAfterBlowup hres T j hj hb s hpr hmk (t + 1) =
        Blowup.strictTransform
          (((BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
                (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                  (DivisorReduction.lowerIdealAfterBlowup T j hj)
                  (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).toMarkedBlowupSequenceData
              T.structMap T.ideal T.mult T.boundary hmk).toMarkedSequenceOfBlowups.transitionMapSucc (t + 1))
          (((BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
                (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
                  (DivisorReduction.lowerIdealAfterBlowup T j hj)
                  (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr)).toMarkedBlowupSequenceData
              T.structMap T.ideal T.mult T.boundary hmk).toMarkedSequenceOfBlowups.center (t + 1))
          (divisorIdealAfterBlowup hres T j hj hb s hpr hmk t) := by
  intro t ht
  rw [MarkedBlowupSequenceData.toMarkedSequence_blowupMorphism, MarkedBlowupSequenceData.toMarkedSequence_center]
  exact ker_embeddingIntoAmbient_succ_eq_strictTransform_prepend hres T j hj hb s hpr t ht
private theorem isSmoothDivisor_prependedAmbientSeq (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissible)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hne : DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (hvl : (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissible)
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      IsSmoothDivisor
        ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).projectionToSpec (t + 1))
        (divisorIdealAfterBlowup hres T j hj hb s hpr hmk t) :=
  hshape.isSmoothDivisor_ker_pre T hV hO hD j hj hne hb hvl s hpr hmk
private theorem prependedDivisorTransform_zero_eq_comap_blowupMorphism (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary) :
    divisorIdealAfterBlowup hres T j hj hb s hpr hmk 0 =
      ((T.boundary.get ⟨j, hj⟩).comap
          (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
            hmk).isoZero.hom).comap
        ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).transitionMapSucc 0) :=
  hshape.ker_pushedEmb_zero_pre T j hj hb s hpr hmk
private theorem orderAtLeastLocus_inter_prependedDivisorTransform_eq_empty
    (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissible)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hne : DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (hvl : (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissible)
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary)
    (hfin : orderAtLeastLocus (s.ideal s.length) T.mult = ∅) :
    orderAtLeastLocus
        ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).ideal (s.length + 1)) T.mult ∩
      ((divisorIdealAfterBlowup hres T j hj hb s hpr hmk s.length).support :
        Set ↥((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
          hmk).schemeAt (s.length + 1))) = ∅ :=
  hfacts.coSupport_inter_ker_eq_empty_pre T hV hO hD j hj hne hb hvl s hpr hfin
private theorem exists_nonzeroOnComponents_certificate_prependedAmbientSeq (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissible)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hne : DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (hvl : (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissible)
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincipalizationCertificate (s.schemeAt t) (s.projectionToSpec t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (divisorIdealAfterBlowup hres T j hj hb s hpr hmk t).subscheme.IdealSheafData,
        NonzeroOnComponents J ∧
        (∀ x : ↥(divisorIdealAfterBlowup hres T j hj hb s hpr hmk t).subscheme,
            (divisorIdealAfterBlowup hres T j hj hb s hpr hmk t).subschemeι x ∉
                (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
                  hmk).otherBoundaryLocus j (t + 1) →
              ∃ V : (divisorIdealAfterBlowup hres T j hj hb s hpr hmk t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
                      hmk).ideal (t + 1)).comap
                    (divisorIdealAfterBlowup hres T j hj hb s hpr hmk t).subschemeι).comap V.ι) ∧
        PrincipalizationCertificate (divisorIdealAfterBlowup hres T j hj hb s hpr hmk t).subscheme
          ((divisorIdealAfterBlowup hres T j hj hb s hpr hmk t).subschemeι ≫
            (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
              hmk).projectionToSpec (t + 1)) J T.mult
          (⇑(divisorIdealAfterBlowup hres T j hj hb s hpr hmk t).subschemeι ⁻¹'
            (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
              hmk).otherBoundaryLocus j (t + 1))
          (((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
            hmk).center (t + 1)).comap
              (divisorIdealAfterBlowup hres T j hj hb s hpr hmk t).subschemeι) := by
  intro t ht
  have := DivisorReduction.isClosedImmersion_embeddingIntoAmbient hres
    blowupPreservesNoetherian T j hj (DivisorReduction.lowerIdealAfterBlowup T j hj)
    (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t
  exact exists_principalizationCertificate_ker_of_isClosedImmersion
    (DivisorReduction.embeddingIntoAmbient hres blowupPreservesNoetherian T j hj
      (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s hpr t)
    (s.projectionToSpec t)
    ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
      hmk).projectionToSpec (t + 1))
    (s.ideal t) (s.center t) T.mult (s.boundaryLocus t)
    ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
      hmk).otherBoundaryLocus j (t + 1))
    ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
      hmk).ideal (t + 1))
    ((DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr
      hmk).center (t + 1))
    (hshape.compositeMap_eq_restricted T j hj hb s hpr hmk t)
    (hshape.boundaryLocus_subset_pre T j hj hb s hpr hmk t ht)
    (hfacts.comap_ctrlIdeal_pre T hV hO hD j hj hne hb hvl s hpr t (le_of_lt ht))
    (center_prependedAmbientSeq_succ_eq_imageIdealSheaf hres T j hj hb s hpr hmk t)
    (MarkedSequenceOfBlowups.nonzeroOnComponents_ideal_of_isAdmissible effectiveCartierSupportContainsNoComponent hvl s t (le_of_lt ht))
    (hcert t ht)
private theorem divisorReductionShape_prependedAmbientBlowupSeq (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (T : MarkedIdealWithBoundary.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.IsAdmissible)
    (hO : T.IsOrderBoundedByMult) (hD : T.IsBalanced hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hne : DivisorReduction.containedComponentsIdeal T j hj ≠ ⊤)
    (hb : Blowup.IsBlowupAlongIdealSheaf (𝟙 T.scheme) (DivisorReduction.containedComponentsIdeal T j hj))
    (hvl : (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissible)
    (s : (DivisorReduction.restrictTwistedToDivisor T j hj).SequenceOfBlowups)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent)
    (hmk : (BlowupSequenceData.prepend (DivisorReduction.containedComponentsIdeal T j hj) hb
        (DivisorReduction.ambientBlowupSeq hres blowupPreservesNoetherian T j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj) s
          hpr)).IsMarked T.structMap T.ideal T.mult T.boundary)
    (hcert : ∀ t < s.length,
      PrincipalizationCertificate (s.schemeAt t) (s.projectionToSpec t) (s.ideal t) T.mult (s.boundaryLocus t) (s.center t))
    (hfin : orderAtLeastLocus (s.ideal s.length) T.mult = ∅) :
    HasSmoothDivisorTransforms T j hj
      (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmk) :=
  divisorReductionShape_of_pullback_then_strictTransforms j hj _ s.length (length_prependedAmbientSeq hres T j hj hb s hpr hmk)
    ((T.boundary.get ⟨j, hj⟩).comap
      (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmk).isoZero.hom)
    (divisorIdealAfterBlowup hres T j hj hb s hpr hmk)
    (hshape.isSmoothDivisor_boundary_comap T hV j hj
      (DivisorReduction.prependedPushedMarkedSeq hres blowupPreservesNoetherian T j hj hb s hpr hmk))
    (isSmoothDivisor_prependedAmbientSeq hres hshape T hV hO hD j hj hne hb hvl s hpr hmk)
    rfl
    (support_center_zero_prependedAmbientBlowupSeq_subset hres hshape T hV j hj hb s hpr hmk)
    (fun t _ => support_center_succ_prependedAmbientBlowupSeq_subset hres hshape T j hj hb s hpr hmk t)
    (isOpen_preimage_support_center_zero_prependedAmbientSeq hres hshape T hV j hj hb s hpr hmk)
    (prependedDivisorTransform_zero_eq_comap_blowupMorphism hres hshape T j hj hb s hpr hmk)
    (prependedDivisorTransform_succ_eq_strictTransform hres T j hj hb s hpr hmk)
    (orderAtLeastLocus_inter_prependedDivisorTransform_eq_empty hres hfacts T hV hO hD j hj hne hb hvl s hpr hmk hfin)
    (exists_nonzeroOnComponents_certificate_prependedAmbientSeq hres hfacts hshape T hV hO hD j hj hne hb hvl s hpr hmk hcert)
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
    (hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (hfacts : DivisorReductionTerminationProperties hres blowupPreservesNoetherian)
    (hshape : PushedBlowupSequenceProperties hres blowupPreservesNoetherian)
    (n : ℕ) (L O : PrincipalizationAssignment.{u})
    (hL : IsMaxOrderReduction (fun d => d < n) L O) (j : ℕ) :
    ∀ (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible), T.krullDimSucc ≤ n → T.IsOrderBoundedByMult →
      T.IsBalanced hV.locallyOfFiniteType → ∀ hj : j < T.boundary.length,
        ∃ (D : (t : ℕ) → (((canonicalAlgorithmRules hres).divisorFamily L j T).schemeAt t).IdealSheafData)
          (b : Bool),
          (∀ t ≤ ((canonicalAlgorithmRules hres).divisorFamily L j T).length,
              IsSmoothDivisor (((canonicalAlgorithmRules hres).divisorFamily L j T).projectionToSpec t) (D t)) ∧
          D 0 = (T.boundary.get ⟨j, hj⟩).comap
              ((canonicalAlgorithmRules hres).divisorFamily L j T).isoZero.hom ∧
          (∀ t < ((canonicalAlgorithmRules hres).divisorFamily L j T).length,
              ((((canonicalAlgorithmRules hres).divisorFamily L j T).center t).support :
                  Set ↥(((canonicalAlgorithmRules hres).divisorFamily L j T).schemeAt t)) ⊆
                ((D t).support : Set ↥(((canonicalAlgorithmRules hres).divisorFamily L j T).schemeAt t))) ∧
          (b = true →
            0 < ((canonicalAlgorithmRules hres).divisorFamily L j T).length ∧
            IsOpen (⇑(D 0).subschemeι ⁻¹'
              (((((canonicalAlgorithmRules hres).divisorFamily L j T).center 0).support :
                Set ↥(((canonicalAlgorithmRules hres).divisorFamily L j T).schemeAt 0)))) ∧
            D 1 = (D 0).comap (((canonicalAlgorithmRules hres).divisorFamily L j T).transitionMapSucc 0)) ∧
          (∀ t < ((canonicalAlgorithmRules hres).divisorFamily L j T).length, (b = true → t ≠ 0) →
              D (t + 1) =
                Blowup.strictTransform (((canonicalAlgorithmRules hres).divisorFamily L j T).transitionMapSucc t)
                  (((canonicalAlgorithmRules hres).divisorFamily L j T).center t) (D t)) ∧
          (orderAtLeastLocus ((canonicalAlgorithmRules hres).divisorFamily L j T).lastIdeal T.mult ∩
              ((D ((canonicalAlgorithmRules hres).divisorFamily L j T).length).support :
                Set ↥(((canonicalAlgorithmRules hres).divisorFamily L j T).schemeAt
                  ((canonicalAlgorithmRules hres).divisorFamily L j T).length)) = ∅) ∧
          (∀ t < ((canonicalAlgorithmRules hres).divisorFamily L j T).length, (b = true → t ≠ 0) →
            ∃ J : (D t).subscheme.IdealSheafData,
              NonzeroOnComponents J ∧
              (∀ x : ↥(D t).subscheme,
                  (D t).subschemeι x ∉
                      ((canonicalAlgorithmRules hres).divisorFamily L j T).otherBoundaryLocus j t →
                    ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                      J.comap V.ι =
                        ((((canonicalAlgorithmRules hres).divisorFamily L j T).ideal t).comap
                          (D t).subschemeι).comap V.ι) ∧
              PrincipalizationCertificate (D t).subscheme
                ((D t).subschemeι ≫ ((canonicalAlgorithmRules hres).divisorFamily L j T).projectionToSpec t) J T.mult
                (⇑(D t).subschemeι ⁻¹'
                  ((canonicalAlgorithmRules hres).divisorFamily L j T).otherBoundaryLocus j t)
                ((((canonicalAlgorithmRules hres).divisorFamily L j T).center t).comap (D t).subschemeι)) := by
  intro T hV hdim hO hD hj
  have hNoe : AlgebraicGeometry.IsNoetherian T.scheme :=
    DivisorReduction.isNoetherian_scheme_of_isAdmissible T hV
  show HasSmoothDivisorTransforms T j hj ((canonicalAlgorithmRules hres).divisorFamily L j T)
  rw [divisorFamily_canonicalAlgorithmRules_eq_divisorReductionSeq hres L j T]
  by_cases hcs : orderAtLeastLocus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [DivisorReduction.divisorReductionSeq_eq_empty_of_orderAtLeastLocus_eq_empty hres blowupPreservesNoetherian T
      (fun S _ => L S) j hj hcs]
    exact divisorReductionShape_of_orderAtLeastLocus_empty j hj
      (emptyMarkedSequenceOfBlowups T.structMap T.ideal T.mult T.boundary)
      (emptyMarkedSequenceOfBlowups_length T.structMap T.ideal T.mult T.boundary)
      (hshape.isSmoothDivisor_boundary_comap T hV j hj
        (emptyMarkedSequenceOfBlowups T.structMap T.ideal T.mult T.boundary)) hcs
  · have hcoNE : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases DivisorReduction.divisorReductionSeq_eq_ambientBlowupSeq_or_prepend hres hfacts L j T hV hj hO hD hcs with
      ⟨htop, hpr, hmk0, heq⟩ | ⟨hne, hb, hpr, hmk0, heq⟩
    · have hvl : (DivisorReduction.restrictToDivisor T j hj).IsAdmissible :=
        hfacts.valid_lowerTop T hV hO hD j hj htop
      have hdimlow : (DivisorReduction.restrictToDivisor T j hj).krullDimSucc < n :=
        lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcoNE j hj
          (DivisorReduction.lowerIdealWithoutBlowup T) (DivisorReduction.lowerBoundaryWithoutBlowup T)) hdim
      have hfin : orderAtLeastLocus ((L (DivisorReduction.restrictToDivisor T j hj)).ideal
          (L (DivisorReduction.restrictToDivisor T j hj)).length) T.mult = ∅ := by
        have hr := hL.resolves (DivisorReduction.restrictToDivisor T j hj) hvl hdimlow
        rw [MarkedSequenceOfBlowups.isResolution_iff, MarkedSequenceOfBlowups.lastIdeal_eq] at hr
        exact hr
      rw [heq hmk0]
      exact divisorReductionShape_ambientBlowupSeq hres hfacts hshape T hV hO hD j hj htop hvl
        (L (DivisorReduction.restrictToDivisor T j hj)) hpr hmk0
        (fun t ht => hL.cert (DivisorReduction.restrictToDivisor T j hj) hvl hdimlow t ht) hfin
    · have hvl : (DivisorReduction.restrictTwistedToDivisor T j hj).IsAdmissible :=
        hfacts.valid_lowerPre T hV hO hD j hj hne
      have hdimlow : (DivisorReduction.restrictTwistedToDivisor T j hj).krullDimSucc < n :=
        lt_of_lt_of_le (hfacts.lowerTriple_dim_lt T hV hcoNE j hj
          (DivisorReduction.lowerIdealAfterBlowup T j hj) (DivisorReduction.lowerBoundaryAfterBlowup T j hj)) hdim
      have hfin : orderAtLeastLocus ((L (DivisorReduction.restrictTwistedToDivisor T j hj)).ideal
          (L (DivisorReduction.restrictTwistedToDivisor T j hj)).length) T.mult = ∅ := by
        have hr := hL.resolves (DivisorReduction.restrictTwistedToDivisor T j hj) hvl hdimlow
        rw [MarkedSequenceOfBlowups.isResolution_iff, MarkedSequenceOfBlowups.lastIdeal_eq] at hr
        exact hr
      rw [heq hmk0]
      exact divisorReductionShape_prependedAmbientBlowupSeq hres hfacts hshape T hV hO hD j hj hne hb hvl
        (L (DivisorReduction.restrictTwistedToDivisor T j hj)) hpr hmk0
        (fun t ht => hL.cert (DivisorReduction.restrictTwistedToDivisor T j hj) hvl hdimlow t ht) hfin
end FunctorialResolution.EmbeddedResolution
