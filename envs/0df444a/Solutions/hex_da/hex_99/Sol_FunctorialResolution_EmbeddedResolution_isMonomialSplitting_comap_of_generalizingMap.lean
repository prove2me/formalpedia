-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.isMonomialSplitting_comap_of_generalizingMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:05:18.440145+00:00
-- url     : https://prove2.me/submissions/c6c5804f-1544-45cb-9df1-bff23f8e4952

import Mathlib
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_2b.hex_33.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IrreducibleComponentsOfSupport
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_7c.hex_dd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPartAlongDivisor
import Definitions.hex_16.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialSplitting
import Definitions.hex_2b.hex_8b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialSplittingFlatPullback
import Theorems.hex_87.hex_16.Thm_FunctorialResolution_EmbeddedResolution_support_comap_subset_biUnion
import Theorems.hex_9d.hex_21.Thm_FunctorialResolution_EmbeddedResolution_IsMonomialIn_comap_of_isMonomialIn
import Theorems.hex_16.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_irreducibleComponents_not_subset_support_comap
import Theorems.hex_0b.hex_2f.Thm_P2M_RH_AlgebraicGeometry_Scheme_IdealSheafData_comap_mul_ffd4b47c5064b9ee


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
universe u
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {X Y : Scheme.{u}}
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (h : Y ⟶ X)
    (hg : GeneralizingMap (fun y : Y => h.base y)) {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : IsMonomialSplitting E I M N) :
    IsMonomialSplitting (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) where
  eq_mul := by rw [hs.eq_mul, Scheme.IdealSheafData.comap_mul]
  monomial_support := support_comap_subset_biUnion h E M hs.monomial_support
  monomial := hs.monomial.comap_of_isMonomialIn h
  transversal := irreducibleComponents_not_subset_support_comap h hg E N hs.transversal
end FunctorialResolution.EmbeddedResolution
