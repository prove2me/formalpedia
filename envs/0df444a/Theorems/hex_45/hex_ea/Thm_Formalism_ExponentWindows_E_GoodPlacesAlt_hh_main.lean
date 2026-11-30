-- Prove2me | Theorems.hex_45.hex_ea.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_main
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.hh_main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:31:51.766059+00:00
-- url     : https://prove2.me/theorems/45ea0e62-c608-5479-ad2b-521bca2451f1
-- title:
--   Good Places Alt: hh main
-- statement:
--   The Good Places Alt construction uses the hh main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L679-L754
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L679-L754

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.hh_main {u₁ : O} (hE : B.GammaXUnitShape u₁) (h9 : L.P9) (c : ZMod n) {z : V}
    (hz : z ∈ sm X (L.N c)) (k : ℕ) :
    ∃ (b : ℕ → ℕ) (d : ℕ → V),
      (∀ r, 1 ≤ r → r ≤ k → hhA B.ℓ r + b r = hhA B.ℓ k ∧ d r ∈ L.N c) ∧
      (L.γ c (∑ r ∈ Finset.Ico 1 (k + 1), (B.lc ^ b r * X ^ r) • d r) -
        ∑ r ∈ Finset.Ico 1 (k + 1), (B.lc ^ b r * X ^ r) • d r) - B.lc ^ hhA B.ℓ k • z ∈
        sm (X ^ (k + 1)) (L.N c) := by sorry
