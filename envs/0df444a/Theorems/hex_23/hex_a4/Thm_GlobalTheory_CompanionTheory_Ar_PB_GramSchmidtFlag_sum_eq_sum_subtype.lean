-- Prove2me | Theorems.hex_23.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_sum_eq_sum_subtype
-- name    : GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.sum_eq_sum_subtype
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:16:57.780787+00:00
-- url     : https://prove2.me/theorems/23a48707-a55a-451a-b145-08aaf25cae4c
-- title:
--   Gram Schmidt Flag: sum eq sum subtype
-- statement:
--   The Gram Schmidt Flag construction uses the sum eq sum subtype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean#L46-L51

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

theorem GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.sum_eq_sum_subtype (p : Fin N → Prop) [DecidablePred p] (f : Fin N → ℂ)
    (h : ∀ a, ¬ p a → f a = 0) : ∑ a, f a = ∑ a : {a // p a}, f a := by sorry
