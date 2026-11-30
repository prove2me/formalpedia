-- Prove2me | Theorems.hex_03.hex_9f.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_C
-- name    : Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.phiIt_C
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:29.818721+00:00
-- url     : https://prove2.me/theorems/039fceca-d35d-4444-bd04-9d5e4083f3df
-- title:
--   Idempotent Normal Forms Rho Facts: phi It C
-- statement:
--   The Idempotent Normal Forms Rho Facts construction uses the phi It C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L95-L97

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

theorem Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.phiIt_C (i : ZMod n) (k : ℕ) (m : O) (v : V) :
    L.phiIt i k (C m • v) = C m • L.phiIt i k v := by sorry
