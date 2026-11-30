-- Prove2me | Theorems.hex_29.hex_92.Thm_PositivityTheory_HtPt_Weilfun_weilUnit_comp
-- name    : PositivityTheory.HtPt.Weilfun.weilUnit_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:21.831431+00:00
-- url     : https://prove2.me/theorems/299264a7-2567-4fdf-bf5b-2351ac0a7453
-- title:
--   Weilfun: weil Unit comp
-- statement:
--   The Weilfun construction uses the weil Unit comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/WeilfunCore.lean#L75-L78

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

theorem PositivityTheory.HtPt.Weilfun.weilUnit_comp (c : CubicalStr G L) (N : ℕ) {T T' : Over S} (r : T' ⟶ T) {x y : T ⟶ G} (hx : x ^ N = 1)
    (hy : y ^ N = 1) (hx' : (r ≫ x) ^ N = 1) (hy' : (r ≫ y) ^ N = 1) :
    (weilUnit c N T' (r ≫ x) (r ≫ y) hx' hy').val = r.left.appTop.hom (weilUnit c N T x y hx hy).val := by sorry
