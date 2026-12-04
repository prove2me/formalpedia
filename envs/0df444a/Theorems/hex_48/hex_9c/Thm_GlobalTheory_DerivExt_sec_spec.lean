-- Prove2me | Theorems.hex_48.hex_9c.Thm_GlobalTheory_DerivExt_sec_spec
-- name    : GlobalTheory.DerivExt.sec_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:53:28.553436+00:00
-- url     : https://prove2.me/theorems/489cbb9b-4bc0-5d24-82ee-10154a32e3b2
-- title:
--   Deriv Ext: sec spec
-- statement:
--   The Deriv Ext construction uses the sec spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsDerivationNonPthPower.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsDerivationNonPthPower.lean#L68-L71

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_80.hex_b1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsDerivationNonPthPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.DerivExt
open TrivSqZeroExt
variable {K : Type} [Field K]

theorem GlobalTheory.DerivExt.sec_spec (R : Subring (TrivSqZeroExt K K)) (h0 : ∀ r ∈ R, r.fst = 0 → r = 0)
    (hinv : ∀ r ∈ R, r.fst ≠ 0 → ∃ t ∈ R, r * t = 1) (a : fieldOf R hinv) :
    sec R h0 hinv a ∈ R ∧ (sec R h0 hinv a).fst = a := by sorry
