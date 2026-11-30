-- Prove2me | Theorems.hex_24.hex_0b.Thm_P2M_GlobalTheory_AdaptedChart_analyticAt_aff__b6b8789f95e4
-- name    : P2M_GlobalTheory_AdaptedChart_analyticAt_aff__b6b8789f95e4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:25:21.29307+00:00
-- url     : https://prove2.me/theorems/240b2bd9-6bb3-4b61-9cbb-4be47bfc6a56
-- title:
--   P2 M Global Theory Adapted Chart analytic At aff  b6b8789f95e4: P2 M Global Theory Adapted Chart analytic At aff  b6b8789f95e4
-- statement:
--   The P2 M Global Theory Adapted Chart analytic At aff  b6b8789f95e4 construction uses the P2 M Global Theory Adapted Chart analytic At aff  b6b8789f95e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryLocalChartExists.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryLocalChartExists.lean#L83-L85

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_8c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.AdaptedChart
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]

theorem P2M_GlobalTheory_AdaptedChart_analyticAt_aff__b6b8789f95e4 (c : Fin D → ℂ) (a : ℂ) (w : Fin D → ℂ) :
    AnalyticAt ℂ (fun z : Fin D → ℂ => a • z + c) w := by sorry

alias «GlobalTheory».«AdaptedChart».«analyticAt_aff'» := P2M_GlobalTheory_AdaptedChart_analyticAt_aff__b6b8789f95e4
