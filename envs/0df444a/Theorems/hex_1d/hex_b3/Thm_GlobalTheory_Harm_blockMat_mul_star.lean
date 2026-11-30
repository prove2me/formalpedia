-- Prove2me | Theorems.hex_1d.hex_b3.Thm_GlobalTheory_Harm_blockMat_mul_star
-- name    : GlobalTheory.Harm.blockMat_mul_star
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:12:50.676999+00:00
-- url     : https://prove2.me/theorems/1db347f4-3dc4-5aef-9a0e-21362ea61617
-- title:
--   Harm: block Mat mul star
-- statement:
--   The Harm construction uses the block Mat mul star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L172-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L172-L179

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.Harm.blockMat_mul_star {k l : κ} (hkl : k ≠ l) {c s s' : ℂ} (h1 : c * star c + s' * star s' = 1)
    (h2 : s * star s + c * star c = 1) (h3 : c * star s + s' * star c = 0) :
    blockMat k l c s s' * star (blockMat k l c s s') = 1 := by sorry
