-- Prove2me | Theorems.hex_3e.hex_ba.Thm_GlobalTheory_DerivExt_good_sSup
-- name    : GlobalTheory.DerivExt.good_sSup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:56:32.019372+00:00
-- url     : https://prove2.me/theorems/3eba7af3-3c00-5bcd-be3c-c04fe3ef35f3
-- title:
--   Deriv Ext: good s Sup
-- statement:
--   The Deriv Ext construction uses the good s Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsDerivationNonPthPower.lean#L73-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsDerivationNonPthPower.lean#L73-L90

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

theorem GlobalTheory.DerivExt.good_sSup (p : ℕ) (f : K) (c : Set (Subring (TrivSqZeroExt K K)))
    (hc : c ⊆ {R | Good p f R}) (hch : IsChain (· ≤ ·) c) (y : Subring (TrivSqZeroExt K K))
    (hy : y ∈ c) : Good p f (sSup c) ∧ ∀ z ∈ c, z ≤ sSup c := by sorry
