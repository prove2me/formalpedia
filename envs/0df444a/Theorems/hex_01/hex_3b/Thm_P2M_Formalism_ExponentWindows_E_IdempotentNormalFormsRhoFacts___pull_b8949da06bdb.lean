-- Prove2me | Theorems.hex_01.hex_3b.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___pull_b8949da06bdb
-- name    : P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___pull_b8949da06bdb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:32:53.831238+00:00
-- url     : https://prove2.me/theorems/013bd211-f8a7-54f4-9282-301e87b04f3d
-- title:
--   P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   pull b8949da06bdb: P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   pull b8949da06bdb
-- statement:
--   The P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   pull b8949da06bdb construction uses the P2 M Formalism Exponent Windows E Idempotent Normal Forms Rho Facts   pull b8949da06bdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L136-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L136-L158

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

theorem P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___pull_b8949da06bdb (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i)) {i : ZMod n} {k : ℕ} {v : V}
    (hv : v ∈ L.pull i k) : L.γ (i + (k : ZMod n)) v ∈ L.pull i k := by sorry

alias «Formalism».«ExponentWindows».«E».«IdempotentNormalFormsRhoFacts».«γ_pull» := P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___pull_b8949da06bdb
