-- Prove2me | Theorems.hex_03.hex_4d.Thm_LevelTowerAlt_sum_log_prime_ratio_le
-- name    : LevelTowerAlt.sum_log_prime_ratio_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:51:30.365243+00:00
-- url     : https://prove2.me/theorems/034df1f0-1254-465f-84ab-1372592fd8c0
-- title:
--   Level Tower Alt: sum log prime ratio le
-- statement:
--   The Level Tower Alt construction uses the sum log prime ratio le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SumLogPrimeRatioLe.lean#L28-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SumLogPrimeRatioLe.lean#L28-L61

import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPrimeLogDivPredLeLogAdd
import Definitions.hex_de.hex_f9.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SumLogPrimeRatioLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open LevelTowerAlt

theorem LevelTowerAlt.sum_log_prime_ratio_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S S₀ : Finset ℕ) (B : ℕ), 2 ≤ B → (∀ p ∈ S, p.Prime ∧ (p ≤ B ∨ p ∈ S₀)) → S₀.card ≤ B → ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ C * Real.log B := by sorry
