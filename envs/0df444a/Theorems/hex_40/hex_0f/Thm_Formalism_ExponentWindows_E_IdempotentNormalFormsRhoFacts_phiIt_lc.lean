-- Prove2me | Theorems.hex_40.hex_0f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_lc
-- name    : Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.phiIt_lc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:35:01.886781+00:00
-- url     : https://prove2.me/theorems/400f9b59-6d2b-5792-8cdb-351fe0eafe17
-- title:
--   Idempotent Normal Forms Rho Facts: phi It lc
-- statement:
--   The Idempotent Normal Forms Rho Facts construction uses the phi It lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L99-L101

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.phiIt_lc (i : ZMod n) (k K : ℕ) (v : V) :
    L.phiIt i k (B.lc ^ K • v) = B.lc ^ K • L.phiIt i k v := by sorry
