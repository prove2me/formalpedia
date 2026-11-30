-- Prove2me | Theorems.hex_11.hex_90.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_phiIt_succ__ede438e254d1
-- name    : P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_phiIt_succ__ede438e254d1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:31.563076+00:00
-- url     : https://prove2.me/theorems/1190d314-b28b-5097-b613-23df60cf30a8
-- title:
--   P2 M Formalism Exponent Windows E Good Places Alt phi It succ  ede438e254d1: P2 M Formalism Exponent Windows E Good Places Alt phi It succ  ede438e254d1
-- statement:
--   The P2 M Formalism Exponent Windows E Good Places Alt phi It succ  ede438e254d1 construction uses the P2 M Formalism Exponent Windows E Good Places Alt phi It succ  ede438e254d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L205-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L205-L216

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
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_phiIt_succ__ede438e254d1 (i : ZMod n) (k : ℕ) (v : V) :
    L.phiIt i (k + 1) v = L.phiIt (i + 1) k (L.φ (i + 1) v) := by sorry

alias «Formalism».«ExponentWindows».«E».«GoodPlacesAlt».«phiIt_succ'» := P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_phiIt_succ__ede438e254d1
