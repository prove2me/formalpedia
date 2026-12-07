-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MonomialCenterGeometry.smooth_componentUnionIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:45:26.732489+00:00
-- url     : https://prove2.me/submissions/7b1c0a1b-63ec-4388-8e77-aa474544d87b

import Mathlib
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_8a.hex_39.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_IdealSheafOpenRestriction
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_8c.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CoordinateSubspaceIdeal
import Definitions.hex_40.hex_f2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_IntersectionComponents
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_f2.hex_be.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_ComponentUnionIdeal
import Theorems.hex_bd.hex_a0.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenterGeometry_isClosed_componentUnionOpens
import Theorems.hex_1f.hex_2a.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenterGeometry_componentUnionIdeal_eq_openSubschemeKer
import Theorems.hex_91.hex_96.Thm_FunctorialResolution_EmbeddedResolution_MonomialChart_smooth_intersectionIdeal_subscheme
import Theorems.hex_56.hex_46.Thm_P2M_FunctorialResolution_EmbeddedResolution_smooth_subscheme__openSubschemeKer_comp_6059cd915ff9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MonomialCenterGeometry
namespace FunctorialResolution.EmbeddedResolution.MonomialCenterGeometry
theorem _root_.solution : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ intersectionComponents T.boundary J,
        ∀ (hop : IsOpen (⇑(intersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          AlgebraicGeometry.Smooth
            ((componentUnionIdeal T.boundary J 𝒞 hop).subschemeι ≫ T.structMap) := by
  intro T hT J 𝒞 h𝒞 hop
  have hsm : AlgebraicGeometry.Smooth ((intersectionIdeal T.boundary J).subschemeι ≫ T.structMap) :=
    MonomialChart.smooth_intersectionIdeal_subscheme T hT J
  rw [componentUnionIdeal_eq_openSubschemeKer T J 𝒞 hop]
  exact smooth_subschemeι_openSubschemeKer_comp (intersectionIdeal T.boundary J)
    (componentUnionOpens T.boundary J 𝒞 hop)
    (isClosed_componentUnionOpens T hT J 𝒞 h𝒞 hop) T.structMap
end FunctorialResolution.EmbeddedResolution.MonomialCenterGeometry
