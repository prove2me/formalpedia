-- Prove2me | Theorems.hex_3f.hex_48.Thm_GlobalTheory_SubringSeries_coeff_frob_cases
-- name    : GlobalTheory.SubringSeries.coeff_frob_cases
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:55:05.826471+00:00
-- url     : https://prove2.me/theorems/3f4803b0-8592-5f1a-8e96-0f247bd0b928
-- title:
--   Subring Series: coeff frob cases
-- statement:
--   The Subring Series construction uses the coeff frob cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L131-L139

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

theorem GlobalTheory.SubringSeries.coeff_frob_cases (F : MvPowerSeries κ K) (n : κ →₀ ℕ) :
    coeff n (frob p hp σ κ F) = 0 ∨ ∃ m, p • m = n ∧ coeff n (frob p hp σ κ F) = σ (coeff m F) := by sorry
