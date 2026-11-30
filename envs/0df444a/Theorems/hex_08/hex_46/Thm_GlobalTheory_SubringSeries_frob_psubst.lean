-- Prove2me | Theorems.hex_08.hex_46.Thm_GlobalTheory_SubringSeries_frob_psubst
-- name    : GlobalTheory.SubringSeries.frob_psubst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:55:14.845709+00:00
-- url     : https://prove2.me/theorems/0846087a-1285-5e15-9c95-95b908144f29
-- title:
--   Subring Series: frob psubst
-- statement:
--   The Subring Series construction uses the frob psubst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L127-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L127-L129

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

theorem GlobalTheory.SubringSeries.frob_psubst {a : MvPowerSeries κ K} (ha : constantCoeff a = 0) (f : PowerSeries K) :
    frob p hp σ κ (f.subst a) = (PowerSeries.map σ f).subst (frob p hp σ κ a) := by sorry
