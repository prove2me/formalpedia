-- Prove2me | Theorems.hex_2a.hex_1b.Thm_GlobalTheory_SubringSeries_C_mem
-- name    : GlobalTheory.SubringSeries.C_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:55:24.216003+00:00
-- url     : https://prove2.me/theorems/2a1b95d2-6fce-47a2-883c-4bad82610fe7
-- title:
--   Subring Series: C mem
-- statement:
--   The Subring Series construction uses the C mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L33-L38

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}

theorem GlobalTheory.SubringSeries.C_mem {a : K} (ha : a ∈ A) : (C a : MvPowerSeries κ K) ∈ intS A κ := by sorry
