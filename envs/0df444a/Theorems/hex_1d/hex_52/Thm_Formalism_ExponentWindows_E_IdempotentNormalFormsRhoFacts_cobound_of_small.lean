-- Prove2me | Theorems.hex_1d.hex_52.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_cobound_of_small
-- name    : Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.cobound_of_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:36.462083+00:00
-- url     : https://prove2.me/theorems/1d5273e6-f034-436a-8047-eafdaf401242
-- title:
--   Idempotent Normal Forms Rho Facts: cobound of small
-- statement:
--   The Idempotent Normal Forms Rho Facts construction uses the cobound of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L313-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/RhoMapFunctorial.lean#L313-L334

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
variable {L}

theorem Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.cobound_of_small {M : ℕ} (hX : B.γ X ∈ Ideal.span {(X : PowerSeries O)})
    (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i))
    (h2 : ∀ i, ∀ v ∈ sm (X ^ M) (L.N (i - 1)), L.φ i v ∈ sm (X ^ M) (L.N i))
    (h3 : ∀ t : ZMod n → V, (∀ i, t i ∈ sm (X ^ M) (L.N i)) →
      ∃! z : ZMod n → V, (∀ i, z i ∈ sm (X ^ M) (L.N i)) ∧ L.dφ z = t)
    {y z : ZMod n → V} (hc : L.IsCocycle y z) (hy : ∀ i, y i ∈ sm (X ^ M) (L.N i))
    (hz : ∀ i, z i ∈ sm (X ^ M) (L.N i)) : L.IsCobound y z := by sorry
