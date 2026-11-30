-- Prove2me | Theorems.hex_32.hex_5b.Thm_PositivityTheory_HtPt_Pmono_count
-- name    : PositivityTheory.HtPt.Pmono.count
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:26:16.670238+00:00
-- url     : https://prove2.me/theorems/325b9e24-2cdd-40f9-8456-740eb4a1eed1
-- title:
--   Pmono: count
-- statement:
--   The Pmono construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PmonoCount.lean#L45-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PmonoCount.lean#L45-L82

import Mathlib
import Definitions.hex_10.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PmonoCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pmono

theorem PositivityTheory.HtPt.Pmono.count : ∀ (p f : ℕ), 2 ≤ p → ∀ (P : NNReal), P ≠ 0 → ∀ (x xD : Fin f → NNReal) (X XD : (Fin f → Fin p) → NNReal), (∀ n, (x n * xD n) ^ (p - 1) = P) → (∀ d, ∏ n, x n ^ (d n : ℕ) ≤ X d) → (∀ d, ∏ n, xD n ^ (d n : ℕ) ≤ XD d) → (∏ d, X d * XD d) ^ 2 = P ^ (f * p ^ f) → ∀ d, X d = ∏ n, x n ^ (d n : ℕ) ∧ XD d = ∏ n, xD n ^ (d n : ℕ) := by sorry
