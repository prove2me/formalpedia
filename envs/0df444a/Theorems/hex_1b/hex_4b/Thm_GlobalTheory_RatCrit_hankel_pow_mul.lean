-- Prove2me | Theorems.hex_1b.hex_4b.Thm_GlobalTheory_RatCrit_hankel_pow_mul
-- name    : GlobalTheory.RatCrit.hankel_pow_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:27:28.666466+00:00
-- url     : https://prove2.me/theorems/1b4bda38-d6c5-56b0-8bfe-1403182bdfb2
-- title:
--   Rat Crit: hankel pow mul
-- statement:
--   The Rat Crit construction uses the hankel pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRationalPowerSeriesOfAdelicIntegralPositiveRad.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRationalPowerSeriesOfAdelicIntegralPositiveRad.lean#L19-L34

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_ce.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRatOfHankelEventuallyZeroStatement
import Definitions.hex_8d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HankelDeterminantIntegralOfQuotientStatement
import Definitions.hex_19.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRationalPowerSeriesOfAdelicIntegralPositiveRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatCrit
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem GlobalTheory.RatCrit.hankel_pow_mul (a : F) (c : ℕ → F) (n : ℕ) :
    hankel (fun i => a ^ i * c i) n = a ^ (n * (n + 1)) * hankel c n := by sorry
