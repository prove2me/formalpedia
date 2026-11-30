-- Prove2me | Theorems.hex_2d.hex_05.Thm_P2M_GlobalTheory_SubringSeries_finsum_mem__7f0383285be5
-- name    : P2M_GlobalTheory_SubringSeries_finsum_mem__7f0383285be5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:43:56.535649+00:00
-- url     : https://prove2.me/theorems/2d0521bf-3e5e-451f-8dae-abb312a7e130
-- title:
--   P2 M Global Theory Subring Series finsum mem  7f0383285be5: P2 M Global Theory Subring Series finsum mem  7f0383285be5
-- statement:
--   The P2 M Global Theory Subring Series finsum mem  7f0383285be5 construction uses the P2 M Global Theory Subring Series finsum mem  7f0383285be5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L47-L48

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

theorem P2M_GlobalTheory_SubringSeries_finsum_mem__7f0383285be5 {ι : Type} {f : ι → K} (h : ∀ i, f i ∈ A) : ∑ᶠ i, f i ∈ A := by sorry

alias «GlobalTheory».«SubringSeries».«finsum_mem'» := P2M_GlobalTheory_SubringSeries_finsum_mem__7f0383285be5
