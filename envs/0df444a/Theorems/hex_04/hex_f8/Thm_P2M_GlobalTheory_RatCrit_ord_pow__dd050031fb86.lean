-- Prove2me | Theorems.hex_04.hex_f8.Thm_P2M_GlobalTheory_RatCrit_ord_pow__dd050031fb86
-- name    : P2M_GlobalTheory_RatCrit_ord_pow__dd050031fb86
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:14:20.064824+00:00
-- url     : https://prove2.me/theorems/04f88924-5349-5e7a-b474-c3adc296d04b
-- title:
--   P2 M Global Theory Rat Crit ord pow  dd050031fb86: P2 M Global Theory Rat Crit ord pow  dd050031fb86
-- statement:
--   The P2 M Global Theory Rat Crit ord pow  dd050031fb86 construction uses the P2 M Global Theory Rat Crit ord pow  dd050031fb86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRationalPowerSeriesOfAdelicIntegralPositiveRad.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRationalPowerSeriesOfAdelicIntegralPositiveRad.lean#L42-L45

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

theorem P2M_GlobalTheory_RatCrit_ord_pow__dd050031fb86 (v : Place k F) (x : F) (m : ℕ) : ord v (x ^ m) = m * ord v x := by sorry

alias «GlobalTheory».«RatCrit».«ord_pow'» := P2M_GlobalTheory_RatCrit_ord_pow__dd050031fb86
