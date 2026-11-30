-- Prove2me | Theorems.hex_2e.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_hermitian_two_form_eq
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Model.hermitian_two_form_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:10:34.878407+00:00
-- url     : https://prove2.me/theorems/2e9bf401-586e-4ebd-82a3-9c38904dd517
-- title:
--   Model: hermitian two form eq
-- statement:
--   The Model construction uses the hermitian two form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean#L106-L108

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

theorem GlobalTheory.CompanionTheory.Ar.PB.Model.hermitian_two_form_eq (G : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) :
    herm2 G ![1, a] ![1, b] = G 0 0 + G 0 1 * b + (starRingEnd ℂ a) * (G 1 0 + G 1 1 * b) := by sorry
