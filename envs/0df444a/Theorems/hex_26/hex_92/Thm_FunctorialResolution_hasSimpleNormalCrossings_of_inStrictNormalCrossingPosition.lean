-- Prove2me | Theorems.hex_26.hex_92.Thm_FunctorialResolution_hasSimpleNormalCrossings_of_inStrictNormalCrossingPosition
-- name    : FunctorialResolution.hasSimpleNormalCrossings_of_inStrictNormalCrossingPosition
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:45:59.43887+00:00
-- url     : https://prove2.me/theorems/2692dbdc-159f-532c-bf6d-6112a031c977
-- title:
--   Functorial Resolution: has Simple Normal Crossings of in Strict Normal Crossing Position
-- statement:
--   The Functorial Resolution construction uses the has Simple Normal Crossings of in Strict Normal Crossing Position property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/HasSimpleNormalCrossingsOfInStrictNormalCrossing.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/HasSimpleNormalCrossingsOfInStrictNormalCrossing.lean#L39-L44

import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_c5.hex_11.Def_Development_ResolutionOfSingularities_EmbeddedResolution_HironakaTheorem
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_eb.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequenceBoundary
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_61.hex_d7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_PrincipalizationWithRadicalCenters
import Definitions.hex_90.hex_47.Def_Development_ResolutionOfSingularities_HasSimpleNormalCrossingsOfInStrictNormalCrossing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
open FunctorialResolution

theorem FunctorialResolution.hasSimpleNormalCrossings_of_inStrictNormalCrossingPosition {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} (h : FunctorialResolution.EmbeddedResolution.InStrictNormalCrossingPosition p E) :
    HasSimpleNormalCrossings p E := by sorry
