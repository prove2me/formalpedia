-- Prove2me | Theorems.hex_2a.hex_df.Thm_GlobalTheory_ArithmeticHeightTower_Read1_heights_of_form_mix
-- name    : GlobalTheory.ArithmeticHeightTower.Read1.heights_of_form_mix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:26:23.774714+00:00
-- url     : https://prove2.me/theorems/2adfc62d-944a-50e4-92da-bd2a742b202a
-- title:
--   Read1: heights of form mix
-- statement:
--   The Read1 construction uses the heights of form mix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ArakelovCycleHeights/HeightsOfFormMix.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ArakelovCycleHeights/HeightsOfFormMix.lean#L17-L23

import Mathlib
import Definitions.hex_36.hex_93.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_ExistsMetricExtB
import Definitions.hex_ed.hex_ee.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_HeightsOfFormMix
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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Set MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.TwistTop
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.ArithmeticHeightTower GlobalTheory.ArithmeticHeightTower.Read1
open GlobalTheory.Amb GlobalTheory.Published GlobalTheory.Published.Amb

theorem GlobalTheory.ArithmeticHeightTower.Read1.heights_of_form_mix (HF : FormZ) (HM : MixZ) : HeightsZ ∧ HeightsQ := by sorry
