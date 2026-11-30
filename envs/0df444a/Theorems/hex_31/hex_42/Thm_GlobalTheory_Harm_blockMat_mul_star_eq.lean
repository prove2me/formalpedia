-- Prove2me | Theorems.hex_31.hex_42.Thm_GlobalTheory_Harm_blockMat_mul_star_eq
-- name    : GlobalTheory.Harm.blockMat_mul_star_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:12:50.145062+00:00
-- url     : https://prove2.me/theorems/3142cd5b-5dec-5a4c-a19b-fcbb177f81f5
-- title:
--   Harm: block Mat mul star eq
-- statement:
--   The Harm construction uses the block Mat mul star eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L159-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L159-L170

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
set_option maxHeartbeats 2000000

theorem GlobalTheory.Harm.blockMat_mul_star_eq {k l : κ} (hkl : k ≠ l) (c s s' : ℂ) :
    blockMat k l c s s' * star (blockMat k l c s s') =
      1 + single k k (c * star c + s' * star s' - 1) + single l l (s * star s + c * star c - 1) +
        single k l (c * star s + s' * star c) + single l k (s * star c + c * star s') := by sorry
