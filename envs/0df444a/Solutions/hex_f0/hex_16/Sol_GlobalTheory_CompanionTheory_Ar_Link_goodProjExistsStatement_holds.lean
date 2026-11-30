-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Link.goodProjExistsStatement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:04.702858+00:00
-- url     : https://prove2.me/submissions/e23f8f9a-a504-4e57-bdad-3fbcbd22a001

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_30.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodProjExistsStatementHolds
import Theorems.hex_8f.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_goodProjExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Link
namespace GlobalTheory.CompanionTheory.Ar.Link
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Geo.GoodProjExistsStatement :=
  ReciprocityTheory.ChartRestriction.G.Geo.goodProjExists
end GlobalTheory.CompanionTheory.Ar.Link
