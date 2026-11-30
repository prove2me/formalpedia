-- Prove2me | Theorems.hex_11.hex_58.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_measurable_sheetJac_6dc07f7bc78c
-- name    : P2M_GroundTheory_Heights__Heights_SheetAreaCompare_measurable_sheetJac_6dc07f7bc78c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:19:26.234057+00:00
-- url     : https://prove2.me/theorems/11580176-5356-4675-86e8-4b52b7abede7
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Area Compare measurable sheet Jac 6dc07f7bc78c: P2 M Ground Theory Heights  Heights Sheet Area Compare measurable sheet Jac 6dc07f7bc78c
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Area Compare measurable sheet Jac 6dc07f7bc78c construction uses the P2 M Ground Theory Heights  Heights Sheet Area Compare measurable sheet Jac 6dc07f7bc78c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetAreaCompare.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetAreaCompare.lean#L21-L33

import Mathlib
import Definitions.hex_61.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetAreaCompare
import Definitions.hex_ea.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetImageArea
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_b9.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PProjectionFormula
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.SheetAreaCompare
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SheetAreaCompare_measurable_sheetJac_6dc07f7bc78c (s : (Fin d → ℂ) → Fin n → ℂ) : Measurable (sheetJac s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetAreaCompare».«measurable_sheetJac» := P2M_GroundTheory_Heights__Heights_SheetAreaCompare_measurable_sheetJac_6dc07f7bc78c
