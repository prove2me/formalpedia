-- Prove2me | Theorems.hex_03.hex_81.Thm_GlobalTheory_PicLoc_isField_localization
-- name    : GlobalTheory.PicLoc.isField_localization
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:16:26.56155+00:00
-- url     : https://prove2.me/theorems/038139d3-e17b-52e9-8a47-8bcff935fda6
-- title:
--   Pic Loc: is Field localization
-- statement:
--   The Pic Loc construction uses the is Field localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonPicEtaleLocalizationUnitsModulo.lean#L27-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonPicEtaleLocalizationUnitsModulo.lean#L27-L68

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_e3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonPicEtaleLocalizationUnitsModulo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.PicLoc

theorem GlobalTheory.PicLoc.isField_localization (B : Type) [CommRing B] [IsDedekindDomain B] (f : B)
    (h0 : (0 : B) ∉ (IsUnit.submonoid (B ⧸ Ideal.span {f})).comap
      (Ideal.Quotient.mk (Ideal.span {f})).toMonoidHom ⊔ Submonoid.powers f) :
    IsField (Localization ((IsUnit.submonoid (B ⧸ Ideal.span {f})).comap
      (Ideal.Quotient.mk (Ideal.span {f})).toMonoidHom ⊔ Submonoid.powers f)) := by sorry
