-- Prove2me | Theorems.hex_1d.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_logPot_4747b6500dcc
-- name    : P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_logPot_4747b6500dcc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:50:10.333777+00:00
-- url     : https://prove2.me/theorems/1d9b58d6-6954-4244-9140-34d651ebb2c0
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Form Comparison cont Diff log Pot 4747b6500dcc: P2 M Ground Theory Heights  Heights Sheet Form Comparison cont Diff log Pot 4747b6500dcc
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Form Comparison cont Diff log Pot 4747b6500dcc construction uses the P2 M Ground Theory Heights  Heights Sheet Form Comparison cont Diff log Pot 4747b6500dcc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetFormCompare.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetFormCompare.lean#L22-L27

import Mathlib
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_12.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeFormCompare
import Definitions.hex_3d.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PlaneIdealTwoOne
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm ComplexSets
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SheetFormComparison

theorem P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_logPot_4747b6500dcc (N : ℕ) : ContDiff ℝ ∞ (HilbertSamuel.ProjFS.logPot (N := N)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetFormComparison».«contDiff_logPot» := P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_logPot_4747b6500dcc
