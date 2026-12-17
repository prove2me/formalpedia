-- Prove2me | Theorems.hex_37.hex_6d.Thm_GlobalTheory_TChart_not_isComplAt_powerSeries_C
-- name    : GlobalTheory.TChart.not_isComplAt_powerSeries_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:57.46049+00:00
-- url     : https://prove2.me/theorems/376da16c-ce93-5a71-97d3-3456c3e875ec
-- title:
--   TChart: not is Compl At power Series C
-- statement:
--   The TChart construction uses the not is Compl At power Series C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsComplAtPowerSeriesC.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsComplAtPowerSeriesC.lean#L46-L59

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_9e.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsComplAtPowerSeriesC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.TChart
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {φ : GlobalTheory.LocM.InvFun ℤ}

theorem GlobalTheory.TChart.not_isComplAt_powerSeries_C : ¬ IsComplAt (PowerSeries.C (R := ℚ)) := by sorry
