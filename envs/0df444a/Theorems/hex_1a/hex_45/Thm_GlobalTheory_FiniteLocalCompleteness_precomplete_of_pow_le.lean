-- Prove2me | Theorems.hex_1a.hex_45.Thm_GlobalTheory_FiniteLocalCompleteness_precomplete_of_pow_le
-- name    : GlobalTheory.FiniteLocalCompleteness.precomplete_of_pow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:11:06.206483+00:00
-- url     : https://prove2.me/theorems/1a45a650-c837-5085-9d00-56f5775e60ca
-- title:
--   Finite Local Completeness: precomplete of pow le
-- statement:
--   The Finite Local Completeness construction uses the precomplete of pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCompleteOfFinite.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCompleteOfFinite.lean#L27-L38

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_1f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompleteOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.FiniteLocalCompleteness

theorem GlobalTheory.FiniteLocalCompleteness.precomplete_of_pow_le {S : Type} [CommRing S] (I J : Ideal S) [hI : IsPrecomplete I S] (hIJ : I ≤ J) (k : ℕ)
    (hk : J ^ (k + 1) ≤ I) : IsPrecomplete J S := by sorry
