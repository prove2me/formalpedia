-- Prove2me | Theorems.hex_39.hex_2c.Thm_GlobalTheory_T_norm_det_le_of_weighted_entry_bound
-- name    : GlobalTheory.T.norm_det_le_of_weighted_entry_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:06:42.409988+00:00
-- url     : https://prove2.me/theorems/392c5986-9a0e-591f-ad86-a86778d27ccc
-- title:
--   T: norm det le of weighted entry bound
-- statement:
--   The T construction uses the norm det le of weighted entry bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDetLeOfWeightedEntryBoundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDetLeOfWeightedEntryBoundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ba.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetLeOfWeightedEntryBound
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetLeOfWeightedEntryBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_det_le_of_weighted_entry_bound : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u : Equiv.Perm (Fin n)) (w : Fin n → ℝ) (c : ℝ), (∀ a, 0 < w a) → (∀ i b, ‖M i b‖ * (w (u i) * w b) ≤ c) → ‖M.det‖ ≤ (n.factorial : ℝ) * |c| ^ n * ∏ a, (w a)⁻¹ ^ 2 := by sorry
