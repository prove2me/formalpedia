-- Prove2me | Theorems.hex_34.hex_b9.Thm_ReciprocityTheory_L2DbarEstimates_H_perpEntry
-- name    : ReciprocityTheory.L2DbarEstimates.H.perpEntry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T14:28:34.236717+00:00
-- url     : https://prove2.me/theorems/34b9c6a5-c524-4b6a-a343-7ddee3ea59f1
-- title:
--   H: perp Entry
-- statement:
--   The H construction uses the perp Entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/SkodaWeights/HlinVsqPos.lean#L75-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/SkodaWeights/HlinVsqPos.lean#L75-L92

import Definitions.hex_ed.hex_d4.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_SkodaWeightStatement
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_HlinVsqPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.H
open MeasureTheory ReciprocityTheory.L2DbarEstimates ComplexConjugate
open scoped ENNReal InnerProductSpace

theorem ReciprocityTheory.L2DbarEstimates.H.perpEntry : PerpEntryStatement := by sorry
