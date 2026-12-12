-- Prove2me | Theorems.hex_25.hex_65.Thm_GlobalTheory_FiniteLocalCompleteness_isLocalRing_of_complete
-- name    : GlobalTheory.FiniteLocalCompleteness.isLocalRing_of_complete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:11:16.393061+00:00
-- url     : https://prove2.me/theorems/2565af85-d3de-5c02-b7ee-3e4942f360fc
-- title:
--   Finite Local Completeness: is Local Ring of complete
-- statement:
--   The Finite Local Completeness construction uses the is Local Ring of complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCompleteOfFinite.lean#L40-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCompleteOfFinite.lean#L40-L101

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

theorem GlobalTheory.FiniteLocalCompleteness.isLocalRing_of_complete {S : Type} [CommRing S] [IsDomain S] (I : Ideal S) [IsAdicComplete I S]
    [IsArtinianRing (S ⧸ I)] : IsLocalRing S := by sorry
