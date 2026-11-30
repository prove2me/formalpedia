-- Prove2me | Theorems.hex_02.hex_06.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_XM
-- name    : Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.phiIt_XM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:32:57.229875+00:00
-- url     : https://prove2.me/theorems/02066bf3-1080-5e62-aac2-04ae3fe38ff3
-- title:
--   Idempotent Normal Forms Rho Facts: phi It XM
-- statement:
--   The Idempotent Normal Forms Rho Facts construction uses the phi It XM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L172-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L172-L176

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

theorem Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.phiIt_XM {j M g : ℕ} (h3 : ((⇑B.φ)^[j] X) ^ M ∈ Ideal.span {B.ff j M g}) {c : ZMod n}
    {v : V} (hv : v ∈ sm (X ^ M) (L.N c)) : L.phiIt c j v ∈ sm (B.ff j M g) (L.pull c j) := by sorry
