-- Prove2me | Theorems.hex_27.hex_d5.Thm_RootFieldNumerics_M5_gdet_bump
-- name    : RootFieldNumerics.M5.gdet_bump
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:11:14.086712+00:00
-- url     : https://prove2.me/theorems/27d5d32f-c176-53b5-a1c4-3c5c3f59e06e
-- title:
--   M5: gdet bump
-- statement:
--   The M5 construction uses the gdet bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SumChooseLe.lean#L44-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SumChooseLe.lean#L44-L120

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

theorem RootFieldNumerics.M5.gdet_bump (k : ℕ) (hk : 1 ≤ k) (U : ℝ) (hU : 0 < U) (v : Fin N → Polynomial ℝ)
    (hv : ∀ b, Maj (v b) U (1 / U)) :
    ∃ r : Polynomial ℝ, Maj r (2 ^ (k - 1) / (k.factorial : ℝ) * U ^ k) (k / U) ∧
      ∑ c : Fin N, gdet (fun c' : Fin N => N - 1 - (c' : ℕ) + if c' = c then k else 0) v =
        r * gdet (fun c' : Fin N => N - 1 - (c' : ℕ)) v := by sorry
