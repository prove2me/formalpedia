-- Prove2me | Theorems.hex_2f.hex_0d.Thm_GlobalTheory_SubringSeries_pow_congr
-- name    : GlobalTheory.SubringSeries.pow_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:25.788218+00:00
-- url     : https://prove2.me/theorems/2f0df58b-26c0-459e-8df6-9127de5f5415
-- title:
--   Subring Series: pow congr
-- statement:
--   The Subring Series construction uses the pow congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L90-L99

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

theorem GlobalTheory.SubringSeries.pow_congr {R : Type} [CommRing R] (S : Subring R) (p : ℕ) {P Q y : R} (hQ : Q ∈ S) (hy : y ∈ S)
    (h : P = Q + p * y) {k n : ℕ} (hn : p ^ k ∣ n) : ∃ z ∈ S, P ^ n - Q ^ n = (p : R) ^ (k + 1) * z := by sorry
