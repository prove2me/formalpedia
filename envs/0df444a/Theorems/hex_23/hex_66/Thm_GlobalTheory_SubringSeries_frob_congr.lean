-- Prove2me | Theorems.hex_23.hex_66.Thm_GlobalTheory_SubringSeries_frob_congr
-- name    : GlobalTheory.SubringSeries.frob_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:55:17.371078+00:00
-- url     : https://prove2.me/theorems/2366ff93-b165-4601-869b-8aa9be2f9efb
-- title:
--   Subring Series: frob congr
-- statement:
--   The Subring Series construction uses the frob congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L150-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L150-L186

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

theorem GlobalTheory.SubringSeries.frob_congr [Fact p.Prime] (hu : ¬ IsUnit (p : A)) (hσ : ∀ x ∈ A, ∃ y ∈ A, σ x = x ^ p + p * y)
    {P : MvPowerSeries κ K} (hP : P ∈ intS A κ) :
    ∃ y ∈ intS A κ, frob p hp σ κ P = P ^ p + p * y := by sorry
