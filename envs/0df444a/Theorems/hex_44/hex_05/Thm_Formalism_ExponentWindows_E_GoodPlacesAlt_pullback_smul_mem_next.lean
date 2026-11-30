-- Prove2me | Theorems.hex_44.hex_05.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_pullback_smul_mem_next
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.pullback_smul_mem_next
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:37:16.123855+00:00
-- url     : https://prove2.me/theorems/4405c756-6deb-5112-845a-9006ad5ae37e
-- title:
--   Good Places Alt: pullback smul mem next
-- statement:
--   The Good Places Alt construction uses the pullback smul mem next property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L230-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L230-L241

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

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.pullback_smul_mem_next (i : ZMod n) (k h : ℕ) (h5 : L.FrobeniusCobounded (i + 1) h) {y : V}
    (hy : y ∈ L.pull (i + 1) k) : B.p k ^ h • y ∈ L.pull i (k + 1) := by sorry
