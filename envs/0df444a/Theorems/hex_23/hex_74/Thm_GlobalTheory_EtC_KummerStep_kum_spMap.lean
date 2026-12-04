-- Prove2me | Theorems.hex_23.hex_74.Thm_GlobalTheory_EtC_KummerStep_kum_spMap
-- name    : GlobalTheory.EtC.KummerStep.kum_spMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:59:34.666858+00:00
-- url     : https://prove2.me/theorems/2374a566-af78-58b3-a51e-bce2e9abbb15
-- title:
--   Kummer Step: kum sp Map
-- statement:
--   The Kummer Step construction uses the kum sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKummerClassAgreeingNearZeros.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKummerClassAgreeingNearZeros.lean#L23-L37

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_b9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturalityStatement
import Definitions.hex_f7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassKummerClassAdditiveStatement
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKummerClassOnFinerEtaleNbhdCurveStatement
import Definitions.hex_2e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLocalizationEtaleNbhdEqUnitMulPowStatement
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKummerClassAgreeingNearZeros
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerStep

theorem GlobalTheory.EtC.KummerStep.kum_spMap (q : ℕ) [NeZero q] {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (hq : IsUnit (q : A))
    (u : Aˣ) : pull _ (spMap φ) _ _ (kum q (gU A u)) = kum q (gU B (Units.map φ.toMonoidHom u)) := by sorry
