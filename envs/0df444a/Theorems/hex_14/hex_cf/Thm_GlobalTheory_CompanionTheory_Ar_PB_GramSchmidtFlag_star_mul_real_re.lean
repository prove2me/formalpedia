-- Prove2me | Theorems.hex_14.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_star_mul_real_re
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.star_mul_real_re
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:12.071564+00:00
-- url     : https://prove2.me/theorems/14cff784-ade5-4ae7-8c05-faf72aceb220
-- title:
--   Gram Schmidt Flag: star mul real re
-- statement:
--   The Gram Schmidt Flag construction uses the star mul real re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L203-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L203-L205

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.star_mul_real_re (r : ℝ) (z : ℂ) : (star z * ((r : ℂ) * z)).re = r * Complex.normSq z := by sorry
