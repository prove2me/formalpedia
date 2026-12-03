-- Prove2me | solution 1 for WittFrobeniusLift.Bridge.RingBasics.frob_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:09.304481+00:00
-- url     : https://prove2.me/submissions/3fd78228-339f-414b-91d6-d7a5fed3a4d9

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_1a.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Envelope
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Theorems.hex_63.hex_1e.Thm_WittFrobeniusLift_Bridge_RingBasics_WittFrobeniusLiftLemmas_witt_frobenius_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittFrobeniusLift
namespace WittFrobeniusLift
namespace Bridge.RingBasics
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (x : (Reformulated.AutPerF.Ainf l ↥(PadicComplexInt l))), ∃ z : (Reformulated.AutPerF.Ainf l ↥(PadicComplexInt l)), (Reformulated.AutPerF.Ainf.frob l ↥(PadicComplexInt l)) x = x ^ l + (l : (Reformulated.AutPerF.Ainf l ↥(PadicComplexInt l))) * z := by
  intro l _ x
  exact Bridge.RingBasics.WittFrobeniusLiftLemmas.witt_frobenius_lift l _ x
end Bridge.RingBasics
end WittFrobeniusLift
