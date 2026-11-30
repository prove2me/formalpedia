-- Prove2me | Theorems.hex_2a.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_it_pow
-- name    : Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.it_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:22.836172+00:00
-- url     : https://prove2.me/theorems/2a18c3c2-ee97-5d75-9147-1396c712d799
-- title:
--   Idempotent Normal Forms Rho Facts: it pow
-- statement:
--   The Idempotent Normal Forms Rho Facts construction uses the it pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L49-L56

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
variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module (PowerSeries O) V]

theorem Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.it_pow (f : PowerSeries O →ₐ[O] PowerSeries O) (k : ℕ) (a : PowerSeries O) (M : ℕ) :
    (⇑f)^[k] (a ^ M) = ((⇑f)^[k] a) ^ M := by sorry
