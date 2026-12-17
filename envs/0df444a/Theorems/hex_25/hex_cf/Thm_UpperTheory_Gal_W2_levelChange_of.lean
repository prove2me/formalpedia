-- Prove2me | Theorems.hex_25.hex_cf.Thm_UpperTheory_Gal_W2_levelChange_of
-- name    : UpperTheory.Gal.W2.levelChange_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:20:30.091285+00:00
-- url     : https://prove2.me/theorems/25cf7c93-b280-5c68-ba25-b7ff2bf00f17
-- title:
--   W2: level Change of
-- statement:
--   The W2 construction uses the level Change of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PLevelChange.lean#L430-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PLevelChange.lean#L430-L441

import Definitions.hex_48.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LevelChange
import Definitions.hex_17.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PLevelChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo Polynomial
open scoped Matrix TensorProduct Classical
open UpperTheory.Gal.W2
open UpperTheory.Gal.W2.levelStructure

theorem UpperTheory.Gal.W2.levelChange_of :
    UpperTheory.Gal.W2.EigSame → UpperTheory.Gal.W2.LevelChange := by sorry
