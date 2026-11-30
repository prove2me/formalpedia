-- Prove2me | Theorems.hex_3c.hex_9a.Thm_GlobalTheory_CompanionTheory_SecAdd_away_self_eq_one
-- name    : GlobalTheory.CompanionTheory.SecAdd.away_self_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:30.892454+00:00
-- url     : https://prove2.me/theorems/3c9a3144-8d72-564c-bfd3-6c605281d703
-- title:
--   Sec Add: away self eq one
-- statement:
--   The Sec Add construction uses the away self eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOrthogonalIdempotentSum.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionOrthogonalIdempotentSum.lean#L11-L17

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_5c.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionOrthogonalIdempotentSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open CategoryTheory.Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecAdd
variable {S : Type} [CommRing S]

theorem GlobalTheory.CompanionTheory.SecAdd.away_self_eq_one {e : S} (he : IsIdempotentElem e) :
    algebraMap S (Localization.Away e) e = 1 := by sorry
