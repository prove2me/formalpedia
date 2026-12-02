-- Prove2me | Theorems.hex_12.hex_30.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_dvd_tail
-- name    : UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries.dvd_tail
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:04:50.040038+00:00
-- url     : https://prove2.me/theorems/12302910-7246-5cc8-82dd-478a945635f0
-- title:
--   unit Of Root Series: dvd tail
-- statement:
--   The unit Of Root Series construction uses the dvd tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L876-L903
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L876-L903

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
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UnitOfRootAlt
noncomputable section
open Ideal Reformulated.AutPerF
open scoped Nat
open UnitOfRootAlt.Bridge UnitOfRootAlt.Bridge.CrisLoc UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries
variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

theorem UnitOfRootAlt.Bridge.CrisLoc.unitOfRootSeries.dvd_tail (u : Ainf p R) (hu : Ainf.theta p R u = 1) :
    ∃ N, algebraMap (Ainf p R) (Acris p R) (u - 1) ∣
      Acris.log u hu - ∑ k ∈ Finset.range N, (-1) ^ k * term u hu k := by sorry
