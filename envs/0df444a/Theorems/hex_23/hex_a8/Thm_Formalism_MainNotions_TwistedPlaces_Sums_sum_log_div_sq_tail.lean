-- Prove2me | Theorems.hex_23.hex_a8.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_div_sq_tail
-- name    : Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_sq_tail
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:36:37.574305+00:00
-- url     : https://prove2.me/theorems/23a88e01-986f-4743-ae48-d51797abdd72
-- title:
--   Sums: sum log div sq tail
-- statement:
--   The Sums construction uses the sum log div sq tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L198-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L198-L236

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset

theorem Formalism.MainNotions.TwistedPlaces.Sums.sum_log_div_sq_tail (T : Finset ℕ) (A : ℝ) (hA : 2 ≤ A) :
    ∑ l ∈ T.filter (fun l : ℕ => A ≤ (l : ℝ)), Real.log l / (l : ℝ) ^ 2 ≤ 4 * (Real.log A + 2) / A := by sorry
