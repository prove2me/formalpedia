-- Prove2me | Theorems.hex_32.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_gramOf_one
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Model.gramOf_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:10:54.091412+00:00
-- url     : https://prove2.me/theorems/3245e0ae-789d-4980-b384-00a92be3df22
-- title:
--   Model: gram Of one
-- statement:
--   The Model construction uses the gram Of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L11-L12

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.PB.Model.gramOf_one {N : ℕ} (hd : Fin N → ℝ) : gramOf hd 1 = diagonal (fun i => (hd i : ℂ)) := by sorry
