-- Prove2me | Theorems.hex_03.hex_23.Thm_GlobalTheory_Diag_PG_Wit_thresh_coarse
-- name    : GlobalTheory.Diag.PG.Wit.thresh_coarse
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:33:02.760248+00:00
-- url     : https://prove2.me/theorems/0323d7b5-acb7-57bc-82d2-61e4ad2e1831
-- title:
--   Wit: thresh coarse
-- statement:
--   The Wit construction uses the thresh coarse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SmallHostRootDiscriminantLe.lean#L507-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SmallHostRootDiscriminantLe.lean#L507-L519

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}

theorem GlobalTheory.Diag.PG.Wit.thresh_coarse {v : ℝ} (hv : v ≤ 4096) : ThreshNums (P 1) 12 8 8 40 32 36 v 599 := by sorry
