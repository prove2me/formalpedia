-- Prove2me | Theorems.hex_3f.hex_44.Thm_GlobalTheory_T_lowerZeroUpperBlockIndicator_sq_sum_eq_card
-- name    : GlobalTheory.T.lowerZeroUpperBlockIndicator_sq_sum_eq_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:07:58.014428+00:00
-- url     : https://prove2.me/theorems/3f44b2cc-9d85-5faf-80a8-33767718b730
-- title:
--   T: lower Zero Upper Block Indicator sq sum eq card
-- statement:
--   The T construction uses the lower Zero Upper Block Indicator sq sum eq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerZeroUpperBlockIndicatorSqSumEqCardStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerZeroUpperBlockIndicatorSqSumEqCardStatement.lean#L8-L10

import Mathlib
import Definitions.hex_a1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerZeroUpperBlockIndicatorSqSumEqCard
import Mathlib
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_2d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerZeroUpperBlockIndicatorSqSumEqCardStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lowerZeroUpperBlockIndicator_sq_sum_eq_card : ∀ {k : Type} [CommRing k] {b a : ℕ} (r t : ℕ), b = r + t → a = r → ∀ H : Subgroup (GL (Fin r) k),
  ∑ᶠ z : Matrix (Fin b) (Fin a) k, GlobalTheory.LevelVecNorm.suppInd r H z ^ 2 = (Nat.card H : ℝ) := by sorry
