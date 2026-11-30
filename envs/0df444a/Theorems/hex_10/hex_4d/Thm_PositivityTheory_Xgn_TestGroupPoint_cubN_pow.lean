-- Prove2me | Theorems.hex_10.hex_4d.Thm_PositivityTheory_Xgn_TestGroupPoint_cubN_pow
-- name    : PositivityTheory.Xgn.TestGroupPoint.cubN_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:54:28.159297+00:00
-- url     : https://prove2.me/theorems/104d42a5-d3c9-5f65-a7d4-bd939ac9a0a3
-- title:
--   Test Group Point: cub N pow
-- statement:
--   The Test Group Point construction uses the cub N pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CubNMulOfPow.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/CubNMulOfPow.lean#L81-L102

import Mathlib
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Definitions.hex_24.hex_ad.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CubNMulOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}

theorem PositivityTheory.Xgn.TestGroupPoint.cubN_pow (h : IsCub θ) (N M : ℕ) {x : A} (hx : x ^ N = 1) (y : A) :
    cubN θ N 1 x (y ^ M) * cubN θ M 1 y x ^ N = cubN θ N 1 x y ^ M := by sorry
