-- Prove2me | Theorems.hex_3f.hex_01.Thm_P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_sabM___bf20d19e8c4d
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_sabM___bf20d19e8c4d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:26:43.304937+00:00
-- url     : https://prove2.me/theorems/3f016970-4570-5f85-bf84-ea51c2e4c517
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Pullback Sections sab M   bf20d19e8c4d: P2 M Reciprocity Theory Chart Restriction G Pullback Sections sab M   bf20d19e8c4d
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Pullback Sections sab M   bf20d19e8c4d construction uses the P2 M Reciprocity Theory Chart Restriction G Pullback Sections sab M   bf20d19e8c4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridgeA.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridgeA.lean#L181-L182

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_sabM___bf20d19e8c4d (hC : ReciprocityTheory.ChartRestriction.G.Out.CubePullSt) {S S' : Scheme.{0}} (f : S' ⟶ S) (t : SAB H S) :
    (sabM hC f t).φ = pullback.fst t.G.hom f := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«PullbackSections».«sabM_φ» := P2M_ReciprocityTheory_ChartRestriction_G_PullbackSections_sabM___bf20d19e8c4d
