-- Prove2me | Theorems.hex_0f.hex_da.Thm_GlobalTheory_T_globalRankNumberBounds_gaps_exceed
-- name    : GlobalTheory.T.globalRankNumberBounds_gaps_exceed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:34:28.155206+00:00
-- url     : https://prove2.me/theorems/0fda9091-a048-5d93-b499-7f5c80311dbc
-- title:
--   T: global Rank Number Bounds gaps exceed
-- statement:
--   The T construction uses the global Rank Number Bounds gaps exceed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsGapsExceedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsGapsExceedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsGapsExceed
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsGapsExceedStatement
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

theorem GlobalTheory.T.globalRankNumberBounds_gaps_exceed : ∀ eps CD : ℝ, 0 < eps → eps < 1 / 52 → 3 ≤ CD → ∀ C : ℝ, 0 < C → ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ m f k lrd Del : ℝ, RankNums x eps CD m f k lrd Del → ∀ r : ℝ, k ≤ r → r ≤ 2 * k → C * k * m ^ 4 + r * m ^ 10 < 4 * Del ∧ C * k * m ^ 4 + r * m ^ 10 < Real.sqrt (bx x eps) ∧ C * k * m ^ 4 + r * m ^ 10 < x ^ (eps / 100) * r ^ 19 * f ^ 5 * x ^ eps ∧ C * r ^ 19 * f ^ 5 * x ^ eps ≤ x ^ (eps / 100) * r ^ 19 * f ^ 5 * x ^ eps := by sorry
