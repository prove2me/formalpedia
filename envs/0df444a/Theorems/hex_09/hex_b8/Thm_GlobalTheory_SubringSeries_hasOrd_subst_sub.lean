-- Prove2me | Theorems.hex_09.hex_b8.Thm_GlobalTheory_SubringSeries_hasOrd_subst_sub
-- name    : GlobalTheory.SubringSeries.hasOrd_subst_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:10.64692+00:00
-- url     : https://prove2.me/theorems/09b84264-1740-5b07-b906-befab88d230f
-- title:
--   Subring Series: has Ord subst sub
-- statement:
--   The Subring Series construction uses the has Ord subst sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L190-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L190-L205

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

theorem GlobalTheory.SubringSeries.hasOrd_subst_sub {f : PowerSeries K} (h1 : PowerSeries.coeff 1 f = 1) {a b : MvPowerSeries κ K}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) {N : ℕ} (h : HasOrd (N + 1) (a - b)) :
    HasOrd (N + 2) (f.subst a - f.subst b - (a - b)) := by sorry
