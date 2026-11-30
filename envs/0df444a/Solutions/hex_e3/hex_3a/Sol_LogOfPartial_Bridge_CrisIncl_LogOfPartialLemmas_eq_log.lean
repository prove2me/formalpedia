-- Prove2me | solution 1 for LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas.eq_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:14:47.742591+00:00
-- url     : https://prove2.me/submissions/5fbe731f-3c0c-4748-bd28-d6b05d769dc2

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Theorems.hex_9c.hex_ed.Thm_LogOfPartial_Bridge_CrisIncl_LogOfPartialLemmas_eq_truncLog
import Theorems.hex_7f.hex_eb.Thm_Reformulated_AutPerF_Acris_eval_log
import Theorems.hex_20.hex_40.Thm_Reformulated_AutPerF_Acris_ext_eval
import Theorems.hex_dd.hex_22.Thm_Reformulated_AutPerF_BdRPlus_eval_log
import Theorems.hex_97.hex_4c.Thm_Reformulated_AutPerF_BdRPlus_ext_eval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LogOfPartial
open LogOfPartial.Bridge LogOfPartial.Bridge.CrisIncl LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas
open Reformulated.AutPerF
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]
namespace LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas
theorem _root_.solution (u : Ainf p R) (hu : BdRPlus.theta p R (algebraMap (Ainf p R) (BdRPlus p R) u) = 1)
    (y : BdRPlus p R)
    (h : ∀ n : ℕ, ∃ c : AinfInv p R, ((n.factorial : ℕ) : AinfInv p R) * c =
      ∑ k ∈ Finset.range n, (-1) ^ k * ((n.factorial / (k + 1) : ℕ) : AinfInv p R) *
        (algebraMap (Ainf p R) (AinfInv p R) (u - 1)) ^ (k + 1) ∧
      BdRPlus.eval p R n y = Ideal.Quotient.mk _ c) :
    y = BdRPlus.log (algebraMap (Ainf p R) (BdRPlus p R) u) hu := by
  refine BdRPlus.ext_eval fun n => ?_
  obtain ⟨c, hc, hy⟩ := h n
  have e : algebraMap (Ainf p R) (BdRPlus p R) u - 1 =
      algebraMap (AinfInv p R) (BdRPlus p R) (algebraMap (Ainf p R) (AinfInv p R) (u - 1)) := by
    rw [← IsScalarTower.algebraMap_apply, map_sub, map_one]
  rw [hy, BdRPlus.eval_log, eq_truncLog n c _ hc, map_truncLog, e, BdRPlus.eval_algebraMap]
end LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas
