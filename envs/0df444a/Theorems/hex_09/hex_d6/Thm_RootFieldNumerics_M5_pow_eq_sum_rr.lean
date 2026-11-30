-- Prove2me | Theorems.hex_09.hex_d6.Thm_RootFieldNumerics_M5_pow_eq_sum_rr
-- name    : RootFieldNumerics.M5.pow_eq_sum_rr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:11:31.588202+00:00
-- url     : https://prove2.me/theorems/09d6eea7-d793-554b-91cd-e2e6c3f86757
-- title:
--   M5: pow eq sum rr
-- statement:
--   The M5 construction uses the pow eq sum rr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SumChooseLe.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SumChooseLe.lean#L35-L42

import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
import Definitions.hex_70.hex_ce.Def_Development_WeilBound_CoreStatements_FlagImmersions_SumChooseLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5
variable {N : ℕ}

theorem RootFieldNumerics.M5.pow_eq_sum_rr (w : ℕ → Polynomial ℝ) (m a : ℕ) (ha : a < N) :
    w a ^ m = ∑ c : Fin N, (rr w m N).coeff (N - 1 - (c : ℕ)) * w a ^ (N - 1 - (c : ℕ)) := by sorry
