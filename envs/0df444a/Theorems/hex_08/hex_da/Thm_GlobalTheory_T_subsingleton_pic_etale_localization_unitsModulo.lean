-- Prove2me | Theorems.hex_08.hex_da.Thm_GlobalTheory_T_subsingleton_pic_etale_localization_unitsModulo
-- name    : GlobalTheory.T.subsingleton_pic_etale_localization_unitsModulo
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:21:51.886386+00:00
-- url     : https://prove2.me/theorems/08da9e53-3fc3-508f-8b06-46278e1263f6
-- title:
--   T: subsingleton pic etale localization units Modulo
-- statement:
--   The T construction uses the subsingleton pic etale localization units Modulo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonPicEtaleLocalizationUnitsModuloStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonPicEtaleLocalizationUnitsModuloStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonPicEtaleLocalizationUnitsModulo
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_3e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonPicEtaleLocalizationUnitsModuloStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subsingleton_pic_etale_localization_unitsModulo : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B) (A' : Type) [CommRing A'] [Algebra B A'] [Algebra.Etale B A'], Subsingleton (CommRing.Pic (Localization (Algebra.algebraMapSubmonoid A' ((IsUnit.submonoid (B ⧸ Ideal.span {f})).comap (Ideal.Quotient.mk (Ideal.span {f})).toMonoidHom ⊔ Submonoid.powers f)))) := by sorry
