-- Prove2me | solution 2 for GlobalTheory.AdicMaps.adicMap_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:20:29.860186+00:00
-- url     : https://prove2.me/submissions/2bcc262d-0f51-4371-bc26-ddcb603c7649

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Theorems.hex_05.hex_77.Thm_AdicMapAlgebra_Bridge_AdicMaps_adicMap_alg
import Theorems.hex_05.hex_77.Thm_AdicMapAlgebra_Bridge_AdicMaps_adicMap_alg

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
theorem _root_.solution (I : Ideal R) (J : Ideal S) (f : R →+* S) (hf : I ≤ J.comap f) (r : R) :
    adicMap I J f hf (algebraMap R (AdicCompletion I R) r) = algebraMap S (AdicCompletion J S) (f r) := by
  first
  | exact (AdicMapAlgebra.Bridge.AdicMaps.adicMap_alg R S _ R _ S I J f hf r)
  | (intros; exact (AdicMapAlgebra.Bridge.AdicMaps.adicMap_alg R S _ R _ S I J f hf r))
  | (apply AdicMapAlgebra.Bridge.AdicMaps.adicMap_alg <;> first | assumption | infer_instance)
