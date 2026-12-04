-- Prove2me | Theorems.hex_27.hex_c2.Thm_GlobalTheory_Diag_PG_Wit_coarse_witness
-- name    : GlobalTheory.Diag.PG.Wit.coarse_witness
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:15.64423+00:00
-- url     : https://prove2.me/theorems/27c2f6dc-fe7b-5726-a2a7-3f7c223a1361
-- title:
--   Wit: coarse witness
-- statement:
--   The Wit construction uses the coarse witness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SmallHostRootDiscriminantLe.lean#L521-L534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SmallHostRootDiscriminantLe.lean#L521-L534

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

theorem GlobalTheory.Diag.PG.Wit.coarse_witness (D0 : D7) (CG : ℝ) (hC : 0 < CG) : ∃ D : D7, D.host.TT.card = 2 ∧ D.R.f = 8 ∧
    OneScaleDatum D (P 1) 12 36 1 ∧ Nodes D (P 1) 12 ∧ Labels D (P 1) 12 CG := by sorry
