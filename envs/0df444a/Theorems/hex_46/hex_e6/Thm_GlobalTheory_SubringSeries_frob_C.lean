-- Prove2me | Theorems.hex_46.hex_e6.Thm_GlobalTheory_SubringSeries_frob_C
-- name    : GlobalTheory.SubringSeries.frob_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:13:02.943377+00:00
-- url     : https://prove2.me/theorems/46e64d30-9787-5735-84ee-3354270d4ab2
-- title:
--   Subring Series: frob C
-- statement:
--   The Subring Series construction uses the frob C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L110-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L110-L111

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
variable {p : ℕ} {hp : p ≠ 0} {σ : K →+* K}

theorem GlobalTheory.SubringSeries.frob_C (a : K) : frob p hp σ κ (C a) = C (σ a) := by sorry
