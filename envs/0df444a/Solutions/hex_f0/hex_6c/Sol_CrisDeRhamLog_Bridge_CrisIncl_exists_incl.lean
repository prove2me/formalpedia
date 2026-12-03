-- Prove2me | solution 1 for CrisDeRhamLog.Bridge.CrisIncl.exists_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:23:48.568507+00:00
-- url     : https://prove2.me/submissions/fc03de57-3f21-4ff1-bcec-e6685f6361d6

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Theorems.hex_74.hex_48.Thm_Reformulated_AutPerF_AinfInv_exists_p_pow_mul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisDeRhamLog
namespace CrisDeRhamLog
namespace Bridge.CrisIncl
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∃ ι : (Reformulated.AutPerF.Bcris l ↥(PadicComplexInt l)) →+* (Reformulated.AutPerF.BdR l ↥(PadicComplexInt l)), IsCrisDR l ι := by
  intro l _
  refine ⟨Reformulated.AutPerF.Bcris.toBdR l (PadicComplexInt l), fun a => ?_, fun n => ⟨n, fun x => ?_⟩⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, Reformulated.AutPerF.Bcris.toBdR_algebraMap_acris,
      Reformulated.AutPerF.Acris.toBdRPlus_algebraMap_zero]
  · obtain ⟨b, hb⟩ := Reformulated.AutPerF.AcrisZero.exists_p_pow_mul_eq n
      (Reformulated.AutPerF.Acris.toRange l (PadicComplexInt l) n x)
    refine ⟨Reformulated.AutPerF.Acris.toBdRPlus l (PadicComplexInt l) x, b,
      Reformulated.AutPerF.Bcris.toBdR_algebraMap_acris x, ?_⟩
    rw [map_mul, map_pow, map_natCast, Reformulated.AutPerF.Acris.eval_toBdRPlus]
    have h := congrArg Subtype.val hb
    push_cast at h
    exact h
end Bridge.CrisIncl
end CrisDeRhamLog
