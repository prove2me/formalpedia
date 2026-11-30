-- Prove2me | Theorems.hex_39.hex_a6.Thm_FactorialMulEvaluation_Bridge_CrisIncl_FactorialMulEvaluationLemmas_factorial_mul_truncLog
-- name    : FactorialMulEvaluation.Bridge.CrisIncl.FactorialMulEvaluationLemmas.factorial_mul_truncLog
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:12:50.791804+00:00
-- url     : https://prove2.me/theorems/39a65131-3ea6-4fb0-819b-ce82374a4b8b
-- title:
--   Factorial Mul Evaluation Lemmas: factorial mul trunc Log
-- statement:
--   The Factorial Mul Evaluation Lemmas construction uses the factorial mul trunc Log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/FactorialMulTruncLog.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/FactorialMulTruncLog.lean#L58-L71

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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FactorialMulEvaluation
open FactorialMulEvaluation.Bridge FactorialMulEvaluation.Bridge.CrisIncl FactorialMulEvaluation.Bridge.CrisIncl.FactorialMulEvaluationLemmas
open Reformulated.AutPerF

theorem FactorialMulEvaluation.Bridge.CrisIncl.FactorialMulEvaluationLemmas.factorial_mul_truncLog {B : Type*} [CommRing B] [Algebra ℚ B] (n : ℕ) (x : B) :
    ((n.factorial : ℕ) : B) * truncLog n x =
      ∑ k ∈ Finset.range n, (-1) ^ k * ((n.factorial / (k + 1) : ℕ) : B) * x ^ (k + 1) := by sorry
