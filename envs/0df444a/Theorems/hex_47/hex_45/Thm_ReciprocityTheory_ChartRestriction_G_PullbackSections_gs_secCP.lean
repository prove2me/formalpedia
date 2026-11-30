-- Prove2me | Theorems.hex_47.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gs_secCP
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.gs_secCP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:30:00.384649+00:00
-- url     : https://prove2.me/theorems/47456188-9a6f-4680-9ad4-b8ed4b48c7ca
-- title:
--   Pullback Sections: gs sec CP
-- statement:
--   The Pullback Sections construction uses the gs sec CP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridgeA.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridgeA.lean#L131-L134

import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {X Y Y' Z : Scheme.{0}}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.gs_secCP {A' : LB Y'} {A : LB Y} {h : Y' ⟶ Y} (a : ChartPull A' A h) (s : LB.Sec A) (r : Z ⟶ Y') (z : Z)
    (i : A'.ι) (hz : r z ∈ A'.U i) :
    gs r z (A'.U i) ((secCP a s).f i) = gs (r ≫ h) z (A.U (a.idx i)) (s.f (a.idx i)) := by sorry
