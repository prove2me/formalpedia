-- Prove2me | Theorems.hex_35.hex_2f.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_trunc_of
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.trunc_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:34:07.458279+00:00
-- url     : https://prove2.me/theorems/352f63b3-2b69-53ce-9219-4929c5124f9c
-- title:
--   Good Places Alt: trunc of
-- statement:
--   The Good Places Alt construction uses the trunc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L353-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L353-L388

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

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.trunc_of {O : Type} [CommRing O] (B : Base O) (j M g sig : ℕ) (h3 : 3 ≤ B.ℓ)
    (hj : 1 ≤ j) (hE3 : B.E3it j) (hE2 : B.E2 (j - 1)) (hs : SigOK B.ℓ j M g sig) :
    B.Trunc j M g sig := by sorry
