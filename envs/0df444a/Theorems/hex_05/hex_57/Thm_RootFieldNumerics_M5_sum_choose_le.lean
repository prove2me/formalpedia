-- Prove2me | Theorems.hex_05.hex_57.Thm_RootFieldNumerics_M5_sum_choose_le
-- name    : RootFieldNumerics.M5.sum_choose_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:11:55.160128+00:00
-- url     : https://prove2.me/theorems/0557acef-cb26-57c6-8cb8-cbe273bf903b
-- title:
--   M5: sum choose le
-- statement:
--   The M5 construction uses the sum choose le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SumChooseLe.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SumChooseLe.lean#L27-L33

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

theorem RootFieldNumerics.M5.sum_choose_le (M n : ℕ) : ∑ i ∈ Finset.range M, n.choose i ≤ 2 ^ n := by sorry
