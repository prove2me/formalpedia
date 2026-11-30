-- Prove2me | Theorems.hex_0b.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_gramHead_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Model.det_gramHead_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:29.699592+00:00
-- url     : https://prove2.me/theorems/0b924b9c-73a7-4e7b-a97b-882c42716606
-- title:
--   Model: det gram Head ne zero
-- statement:
--   The Model construction uses the det gram Head ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L143-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L143-L153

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

theorem GlobalTheory.CompanionTheory.Ar.PB.Model.det_gramHead_ne_zero {N j k : ℕ} {g : Matrix (Fin N) (Fin N) ℂ} (hg : InFlagDomain N j g)
    (hk : k ≤ N - j) : (gramHead (sigForm N j) k g).det ≠ 0 := by sorry
