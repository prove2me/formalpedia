-- Prove2me | Theorems.hex_26.hex_eb.Thm_GlobalTheory_T_eventually_rankNums_imp_parameter_lower_bounds
-- name    : GlobalTheory.T.eventually_rankNums_imp_parameter_lower_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:31:48.422928+00:00
-- url     : https://prove2.me/theorems/26ebcc17-c1ee-550c-b06a-43e4f573515a
-- title:
--   T: eventually rank Nums imp parameter lower bounds
-- statement:
--   The T construction uses the eventually rank Nums imp parameter lower bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsRankClausesFirstHalfStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsRankClausesFirstHalfStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsRankClausesFirstHalf
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_c5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsRankClausesFirstHalfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Diag.PG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eventually_rankNums_imp_parameter_lower_bounds : ∀ eps CD : ℝ, 0 < eps → eps < 1 / 52 → 3 ≤ CD → ∀ C : ℝ, ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ m f k lrd Del : ℝ, RankNums x eps CD m f k lrd Del → C * m ^ 5 * f * x ^ eps ≤ k ∧ Real.log f ≤ Real.sqrt (m / 2 - 1) ∧ C * x ^ eps ≤ f * Real.log k ∧ C * (m ^ 2 * x ^ eps) ≤ k ∧ C ≤ m ∧ C * x ^ eps ≤ m - 1 ∧ C ≤ k ∧ 1 < x ^ eps := by sorry
