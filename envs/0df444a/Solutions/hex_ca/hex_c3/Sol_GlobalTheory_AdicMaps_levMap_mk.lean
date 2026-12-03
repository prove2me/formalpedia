-- Prove2me | solution 1 for GlobalTheory.AdicMaps.levMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:31:36.784297+00:00
-- url     : https://prove2.me/submissions/bba119e3-d785-46ae-bc8b-888961988d9a

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Theorems.hex_64.hex_47.Thm_AdicLevelMap_Bridge_AdicMaps_levMap_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Formalism.Per
open GlobalTheory GlobalTheory.AdicMaps
open Formalism
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]
namespace GlobalTheory.AdicMaps
theorem _root_.solution (I : Ideal R) (J : Ideal S) (f : R →+* S) (hf : I ≤ J.comap f) (n : ℕ) (r : R) :
    levMap I J f hf n (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (f r) := by
  first | exact @AdicLevelMap.Bridge.AdicMaps.levMap_mk | exact AdicLevelMap.Bridge.AdicMaps.levMap_mk .. | (intros; apply AdicLevelMap.Bridge.AdicMaps.levMap_mk <;> assumption)
end GlobalTheory.AdicMaps
