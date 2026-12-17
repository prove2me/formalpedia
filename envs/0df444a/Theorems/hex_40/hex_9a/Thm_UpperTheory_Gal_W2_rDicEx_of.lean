-- Prove2me | Theorems.hex_40.hex_9a.Thm_UpperTheory_Gal_W2_rDicEx_of
-- name    : UpperTheory.Gal.W2.rDicEx_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:19:02.031933+00:00
-- url     : https://prove2.me/theorems/409adab3-e7d3-5fd8-883e-c54831704ff3
-- title:
--   W2: r Dic Ex of
-- statement:
--   The W2 construction uses the r Dic Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PRDicEx.lean#L309-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PRDicEx.lean#L309-L321

import Definitions.hex_32.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_LineBasis
import Definitions.hex_7c.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PRDicEx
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

theorem UpperTheory.Gal.W2.rDicEx_of :
    UpperTheory.Gal.W2.ArchEx → UpperTheory.Gal.W2.SigB → UpperTheory.Gal.W2.PerExt → UpperTheory.Gal.W2.JStruct → UpperTheory.Gal.W2.JLine → UpperTheory.Gal.W2.RPer → UpperTheory.Gal.W2.PlaceT → UpperTheory.Gal.W2.RDicEx := by sorry
