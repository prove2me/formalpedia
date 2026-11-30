-- Prove2me | Theorems.hex_12.hex_4c.Thm_PositivityTheory_HtPt_Weilfun_gm_weilUnit
-- name    : PositivityTheory.HtPt.Weilfun.gm_weilUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:54:16.788667+00:00
-- url     : https://prove2.me/theorems/124ca63d-2ea7-4d9c-8981-32bcce85dc3f
-- title:
--   Weilfun: gm weil Unit
-- statement:
--   The Weilfun construction uses the gm weil Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean#L51-L54

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Weilfun
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}

theorem PositivityTheory.HtPt.Weilfun.gm_weilUnit (c : CubicalStr G L) (N : ℕ) {T : Over S} {x y : T ⟶ G} (hx : x ^ N = 1) (hy : y ^ N = 1)
    {T' : Over S} (ρ : T' ⟶ T) (z : T'.left) {J} (hJ : Good L.L z J) :
    gm ρ.left z ⊤ (weilUnit c N T x y hx hy) = wq (cubV c z J) N (ρ ≫ x) (ρ ≫ y) := by sorry
