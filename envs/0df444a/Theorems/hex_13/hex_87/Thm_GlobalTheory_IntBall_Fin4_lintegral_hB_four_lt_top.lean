-- Prove2me | Theorems.hex_13.hex_87.Thm_GlobalTheory_IntBall_Fin4_lintegral_hB_four_lt_top
-- name    : GlobalTheory.IntBall.Fin4.lintegral_hB_four_lt_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:41.840138+00:00
-- url     : https://prove2.me/theorems/138744ca-96f2-5666-b873-7c6febeaf131
-- title:
--   Fin4: lintegral h B four lt top
-- statement:
--   The Fin4 construction uses the lintegral h B four lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralCutoffGramBoundMixedBlockRankFourLtTop.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralCutoffGramBoundMixedBlockRankFourLtTop.lean#L134-L139

import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
import Definitions.hex_09.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnGramDeterminantUnitLowerThreeStatement
import Definitions.hex_7e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagGramDensityInequalityComplexStatement
import Definitions.hex_e8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralUpdateSubShearStatement
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_a5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralCutoffGramBoundMixedBlockRankFourLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD MeasureTheory GlobalTheory.IntBall
open scoped ENNReal Matrix
open GlobalTheory GlobalTheory.IntBall GlobalTheory.IntBall.Fin4
noncomputable section

theorem GlobalTheory.IntBall.Fin4.lintegral_hB_four_lt_top : ∀ p0 : ℕ, (p0 = 1 ∨ p0 = 3) → ∫⁻ w : Low 4 → ℂ, hB p0 w < ⊤ := by sorry
