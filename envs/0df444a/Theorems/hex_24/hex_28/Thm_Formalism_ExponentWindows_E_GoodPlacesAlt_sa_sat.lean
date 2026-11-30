-- Prove2me | Theorems.hex_24.hex_28.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_sa_sat
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.sa_sat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:37:22.365098+00:00
-- url     : https://prove2.me/theorems/24281646-0500-5891-ac37-983c89506fd3
-- title:
--   Good Places Alt: sa sat
-- statement:
--   The Good Places Alt construction uses the sa sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L390-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L390-L411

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

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.sa_sat {O : Type} [CommRing O] [IsDomain O] (ϖ : O) [(Ideal.span {ϖ}).IsMaximal]
    (hϖ0 : ϖ ≠ 0) (f : PowerSeries O)
    (hf : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) f ≠ 0) (N : ℕ) :
    ∀ z : PowerSeries O, C (ϖ ^ N) * z ∈ Ideal.span {f} → z ∈ Ideal.span {f} := by sorry
