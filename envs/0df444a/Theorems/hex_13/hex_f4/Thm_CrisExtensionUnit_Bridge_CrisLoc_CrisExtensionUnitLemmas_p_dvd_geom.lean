-- Prove2me | Theorems.hex_13.hex_f4.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_p_dvd_geom
-- name    : CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas.p_dvd_geom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:14:04.681994+00:00
-- url     : https://prove2.me/theorems/13f45492-5e7a-4f56-a50f-50a64ec131b7
-- title:
--   Cris Extension Unit Lemmas: p dvd geom
-- statement:
--   The Cris Extension Unit Lemmas construction uses the p dvd geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsExtensionU.lean#L118-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsExtensionU.lean#L118-L139

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Definitions.hex_89.hex_e4.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsExtensionU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisExtensionUnit
universe u
open CrisExtensionUnit.Bridge CrisExtensionUnit.Bridge.CrisLoc CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
open Ideal Reformulated.AutPerF
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

theorem CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas.p_dvd_geom [IsDomain R] (e : Tilt p R) (he : PreTilt.untilt e = 1) :
    (p : AcrisZero p R) ∣ algebraMap (Ainf p R) (AcrisZero p R)
      (∑ i ∈ Finset.range p, Ainf.teich p e ^ i) := by sorry
