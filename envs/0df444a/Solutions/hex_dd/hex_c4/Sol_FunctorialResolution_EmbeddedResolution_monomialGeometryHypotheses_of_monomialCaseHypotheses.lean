-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.monomialGeometryHypotheses_of_monomialCaseHypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:20:30.908706+00:00
-- url     : https://prove2.me/submissions/75b2d262-6858-4003-a007-744766a1060f

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_1a.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupClosedSubscheme
import Definitions.hex_8f.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ExceptionalMonomialOrder
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_7f.hex_a0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafFieldBaseChange
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_a3.hex_28.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_GeometryHypotheses
import Definitions.hex_9b.hex_c0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MaxOrderReduction
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_8c.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CoordinateSubspaceIdeal
import Definitions.hex_40.hex_f2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_IntersectionComponents
import Definitions.hex_4f.hex_e3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_IntersectionComponentsFlatBaseChange
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_7c.hex_dd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPartAlongDivisor
import Definitions.hex_ad.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BoundaryRelabeling
import Definitions.hex_2b.hex_8b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialSplittingFlatPullback
import Definitions.hex_98.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialSplittingUniqueness
import Definitions.hex_03.hex_e0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_LocallyBoundedOrder
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_48.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IrreducibleComponentsAlongSequence
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_a8.hex_3f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_DimensionNonincreasing
import Definitions.hex_3a.hex_f3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceTransforms
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_9a.hex_a5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionHypotheses
import Theorems.hex_b3.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_pullbackOverField_eq_pullbackAlong
import Theorems.hex_1e.hex_05.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_dim
import Theorems.hex_66.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_transformAt_dim_le
import Theorems.hex_ea.hex_6c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_validOfSameNontrivialBoundary
import Theorems.hex_db.hex_07.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_pullbackAlongIndex_val
import Theorems.hex_a9.hex_92.Thm_FunctorialResolution_EmbeddedResolution_MonomialChart_orderAt_boundary_eq_one
import Theorems.hex_43.hex_18.Thm_FunctorialResolution_EmbeddedResolution_comap_componentUnionIdeal_of_flat
import Theorems.hex_c2.hex_2b.Thm_FunctorialResolution_EmbeddedResolution_componentUnionIdeal_support_eq_sUnion
import Theorems.hex_4c.hex_ef.Thm_FunctorialResolution_EmbeddedResolution_dimensionNonincreasingAlongBlowups
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_effectiveCartierSupportContainsNoComponent
import Theorems.hex_92.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_exists_intersectionComponents_mapsTo_of_flat
import Theorems.hex_76.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_intersectionComponents_pullbackOverField_of_flat
import Theorems.hex_0f.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_exists_orderAt_le
import Theorems.hex_11.hex_53.Thm_FunctorialResolution_EmbeddedResolution_intersectionComponents_disjoint_of_smooth
import Theorems.hex_f2.hex_45.Thm_FunctorialResolution_EmbeddedResolution_intersectionComponents_finite
import Theorems.hex_c0.hex_93.Thm_FunctorialResolution_EmbeddedResolution_isOpen_preimage_sUnion_intersectionComponents
import Theorems.hex_6a.hex_ba.Thm_FunctorialResolution_EmbeddedResolution_pullbackAlongIndex_val
import Theorems.hex_0b.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_pullbackOverFieldIndex_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.MarkedIdealWithBoundary.transformAt_dim
attribute [local simp] FunctorialResolution.EmbeddedResolution.MonomialCenter.pullbackAlongIndex_val



set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (hR : MonomialCaseHypotheses.{u}) :
    MonomialGeometryHypotheses.{u} where
  card_lt_dim := hR.card_lt_dim
  flat_comap_center := by
    intro T hT Y k' hk q g hg hT' J 𝒞 h𝒞 hop
    exact FunctorialResolution.EmbeddedResolution.comap_componentUnionIdeal_of_flat T hT Y k' q g hT' J 𝒞 h𝒞 hop
  center_smooth := hR.center_smooth
  center_snc := hR.center_snc
  center_support := by
    intro T hT J 𝒞 h𝒞 hop
    exact FunctorialResolution.EmbeddedResolution.componentUnionIdeal_support_eq_sUnion T hT J 𝒞 h𝒞 hop
  blowup_total_transform := hR.blowup_total_transform
  flat_components_down := by
    intro T hT Y k' hk q g hg hT' J C' hC'
    exact FunctorialResolution.EmbeddedResolution.exists_intersectionComponents_mapsTo_of_flat T hT Y k' q g hT' J C' hC'
  flat_components_up := by
    intro T hT Y k' hk q g hg hT' J C hC y hy
    exact FunctorialResolution.EmbeddedResolution.exists_mem_intersectionComponents_pullbackOverField_of_flat T hT Y k' q g hT' J C hC y hy
  smooth_components_down := by
    intro T hT Y q h hsm hq hV J C' hC'
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullbackOverField Y T.base q h).IsAdmissible := by
      rw [MarkedIdealWithBoundary.pullbackOverField_eq_pullbackAlong]
      exact hV
    have e : pullbackOverFieldIndex T Y T.base q h = pullbackAlongIndex T Y q h := by
      funext j
      apply Fin.ext
      rw [pullbackOverFieldIndex_val, pullbackAlongIndex_val]
    have hC'' : C' ∈ intersectionComponents (T.pullbackOverField Y T.base q h).boundary
        (Finset.image (pullbackOverFieldIndex T Y T.base q h) J) := by
      rw [e]
      exact hC'
    exact FunctorialResolution.EmbeddedResolution.exists_intersectionComponents_mapsTo_of_flat T hT Y T.base q h hV' J C' hC''
  smooth_components_up := by
    intro T hT Y q h hsm hq hV J C hC y hy
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullbackOverField Y T.base q h).IsAdmissible := by
      rw [MarkedIdealWithBoundary.pullbackOverField_eq_pullbackAlong]
      exact hV
    have e : pullbackOverFieldIndex T Y T.base q h = pullbackAlongIndex T Y q h := by
      funext j
      apply Fin.ext
      rw [pullbackOverFieldIndex_val, pullbackAlongIndex_val]
    obtain ⟨C', hC'mem, hyC', hgen⟩ :=
      FunctorialResolution.EmbeddedResolution.exists_mem_intersectionComponents_pullbackOverField_of_flat T hT Y T.base q h hV' J C hC y hy
    refine ⟨C', ?_, hyC', hgen⟩
    rw [← e]
    exact hC'mem
  components_disjoint := by
    intro T hT J C hC C' hC' hne
    exact FunctorialResolution.EmbeddedResolution.intersectionComponents_disjoint_of_smooth T J (hR.stratum_smooth T hT J) C C' hC hC' hne
  components_finite := by
    intro T hT J
    exact FunctorialResolution.EmbeddedResolution.intersectionComponents_finite T hT J
  components_subset_divisor_iff := hR.components_subset_divisor_iff
  transformed_components := hR.transformed_components
  level_schemeDim_le := by
    intro T hT s i hi
    have h := MarkedIdealWithBoundary.transformAt_dim_le FunctorialResolution.EmbeddedResolution.dimensionNonincreasingAlongBlowups hT s i hi
    rwa [MarkedIdealWithBoundary.transformAt_dim] at h
  stratum_smooth := hR.stratum_smooth
  level_valid := by
    intro T hT s i hi
    exact MarkedIdealWithBoundary.IsAdmissible.transformAt FunctorialResolution.EmbeddedResolution.effectiveCartierSupportContainsNoComponent hT s i hi
  orderAt_bounded := by
    intro T hT I hI
    exact FunctorialResolution.EmbeddedResolution.exists_orderAt_le T hT I hI
  orderAt_comap_off_exceptional := hR.orderAt_comap_off_exceptional
  orderAt_boundary_eq_one := hR.orderAt_boundary_eq_one
  sUnion_isOpen := by
    intro T hT J 𝒞 h𝒞
    exact FunctorialResolution.EmbeddedResolution.isOpen_preimage_sUnion_intersectionComponents T hT J (hR.stratum_smooth T hT J) 𝒞 h𝒞
  withBoundary_valid := by
    intro T hT E' hE
    apply MarkedIdealWithBoundary.validOfSameNontrivialBoundary <;> assumption
end FunctorialResolution.EmbeddedResolution
