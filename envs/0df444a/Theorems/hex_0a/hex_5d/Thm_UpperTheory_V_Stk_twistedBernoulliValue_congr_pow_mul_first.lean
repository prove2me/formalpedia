-- Prove2me | Theorems.hex_0a.hex_5d.Thm_UpperTheory_V_Stk_twistedBernoulliValue_congr_pow_mul_first
-- name    : UpperTheory.V.Stk.twistedBernoulliValue_congr_pow_mul_first
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:21:48.87854+00:00
-- url     : https://prove2.me/theorems/0a5dfce2-6a99-47ad-b929-eb60b5f89362
-- title:
--   Stk: twisted Bernoulli Value congr pow mul first
-- statement:
--   The Stk construction uses the twisted Bernoulli Value congr pow mul first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/TwistedBernoulliValueCongrPowMulFirst.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/TwistedBernoulliValueCongrPowMulFirst.lean#L8-L44

import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
import Definitions.hex_30.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_StickelbergerCarrySpecAndWeightOneCoeffOfOdd
import Definitions.hex_af.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_StickelbergerBernoulliCoeffExpansionModDenominat
import Definitions.hex_5a.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_ExistsBinomialExpansionModSq
import Definitions.hex_c5.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_TwistedBernoulliValueCongrPowMulFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.Stk

theorem UpperTheory.V.Stk.twistedBernoulliValue_congr_pow_mul_first :
    ∀ (M a e : ℕ) [NeZero M], a.Coprime M → Odd a → ∀ b : ZMod M, ∃ z : ℤ,
      Eva M (e + 1) a b = (((b.val : ℤ) ^ e * Eone M a b : ℤ) : ℚ) + (M : ℚ) / (dk (e + 1) : ℚ) * z := by sorry
