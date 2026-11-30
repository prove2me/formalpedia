-- Prove2me | Theorems.hex_3c.hex_6d.Thm_GlobalTheory_SubringSeries_subst_mem
-- name    : GlobalTheory.SubringSeries.subst_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:13:31.741202+00:00
-- url     : https://prove2.me/theorems/3c6d9ee0-3294-4eb2-a111-20118e0d7329
-- title:
--   Subring Series: subst mem
-- statement:
--   The Subring Series construction uses the subst mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L74-L80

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

theorem GlobalTheory.SubringSeries.subst_mem {ι : Type} {a : ι → MvPowerSeries κ K} (ha : HasSubst a) (hA : ∀ i, a i ∈ intS A κ)
    {E : MvPowerSeries ι K} (hE : E ∈ intS A ι) : subst a E ∈ intS A κ := by sorry
