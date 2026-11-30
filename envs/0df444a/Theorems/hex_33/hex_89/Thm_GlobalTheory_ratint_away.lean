-- Prove2me | Theorems.hex_33.hex_89.Thm_GlobalTheory_ratint_away
-- name    : GlobalTheory.ratint_away
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:13:19.068226+00:00
-- url     : https://prove2.me/theorems/33891100-4a52-5157-af91-4f1d53195343
-- title:
--   Global Theory: ratint away
-- statement:
--   The Global Theory construction uses the ratint away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimePowMulRatEqIntOfIntegralAway.lean#L10-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimePowMulRatEqIntOfIntegralAway.lean#L10-L54

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_3c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimePowMulRatEqIntOfIntegralAway
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory
open IsDedekindDomain

theorem GlobalTheory.ratint_away : ∀ (p : ℕ) [Fact p.Prime] (q : ℚ),
    (∀ v : AwayP p, algebraMap ℚ (v.1.adicCompletion ℚ) q ∈ v.1.adicCompletionIntegers ℚ) →
    ∃ m : ℕ, ∃ z : ℤ, (p : ℚ) ^ m * q = z := by sorry
