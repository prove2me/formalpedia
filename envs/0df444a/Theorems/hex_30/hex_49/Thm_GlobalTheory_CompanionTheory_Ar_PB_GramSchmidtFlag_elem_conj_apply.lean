-- Prove2me | Theorems.hex_30.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_elem_conj_apply
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.elem_conj_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:10:37.335276+00:00
-- url     : https://prove2.me/theorems/3049ad8f-825e-4a86-afef-9ad3662c2b7c
-- title:
--   Gram Schmidt Flag: elem conj apply
-- statement:
--   The Gram Schmidt Flag construction uses the elem conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L70-L74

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.elem_conj_apply (A : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) (w : Fin N → ℂ) (i m : Fin N) :
    ((elem k w)ᴴ * A * elem k w) i m =
      A i m + A i k * w m + star (w i) * A k m + star (w i) * A k k * w m := by sorry
