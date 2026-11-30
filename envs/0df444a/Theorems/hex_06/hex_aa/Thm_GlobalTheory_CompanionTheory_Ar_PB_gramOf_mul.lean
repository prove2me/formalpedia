-- Prove2me | Theorems.hex_06.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_PB_gramOf_mul
-- name    : GlobalTheory.CompanionTheory.Ar.PB.gramOf_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:02:11.893331+00:00
-- url     : https://prove2.me/theorems/06aa2d32-34d8-43e0-901c-16045f57a5af
-- title:
--   PB: gram Of mul
-- statement:
--   The PB construction uses the gram Of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetComparableGramBound.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetComparableGramBound.lean#L19-L21

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_bd.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBound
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

theorem GlobalTheory.CompanionTheory.Ar.PB.gramOf_mul {N : ℕ} (hd : Fin N → ℝ) (u g : Matrix (Fin N) (Fin N) ℂ) :
    gramOf hd (u * g) = gᴴ * gramOf hd u * g := by sorry
