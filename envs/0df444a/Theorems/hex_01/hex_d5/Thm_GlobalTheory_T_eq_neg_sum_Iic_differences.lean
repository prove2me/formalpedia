-- Prove2me | Theorems.hex_01.hex_d5.Thm_GlobalTheory_T_eq_neg_sum_Iic_differences
-- name    : GlobalTheory.T.eq_neg_sum_Iic_differences
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:18:19.437993+00:00
-- url     : https://prove2.me/theorems/01d5e0eb-2634-40af-ab5a-3acbb93a73b8
-- title:
--   T: eq neg sum Iic differences
-- statement:
--   The T construction uses the eq neg sum Iic differences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EqNegSumIicDifferencesStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EqNegSumIicDifferencesStatement.lean#L5-L6

import Mathlib
import Definitions.hex_0a.hex_29.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqNegSumIicDifferences
import Definitions.hex_19.hex_68.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqNegSumIicDifferencesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_neg_sum_Iic_differences : ∀ (N : ℕ) (M : Type) [AddCommGroup M] (f : Fin N → M) (i : Fin N), f i = -∑ k ∈ Finset.Iic i, (if h : (k : ℕ) = 0 then -f k else f ⟨(k : ℕ) - 1, by have := k.2; omega⟩ - f k) := by sorry
