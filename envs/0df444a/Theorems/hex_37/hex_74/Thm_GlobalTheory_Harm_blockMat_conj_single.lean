-- Prove2me | Theorems.hex_37.hex_74.Thm_GlobalTheory_Harm_blockMat_conj_single
-- name    : GlobalTheory.Harm.blockMat_conj_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:12:41.059673+00:00
-- url     : https://prove2.me/theorems/3774e30c-fb9b-501d-b594-f3d3bc1a5f50
-- title:
--   Harm: block Mat conj single
-- statement:
--   The Harm construction uses the block Mat conj single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L181-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L181-L193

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

theorem GlobalTheory.Harm.blockMat_conj_single {k l : κ} (hkl : k ≠ l) (c s s' : ℂ) :
    blockMat k l c s s' * single k k 1 * star (blockMat k l c s s') =
      (c * star c) • single k k 1 + (c * star s) • single k l 1 + (s * star c) • single l k 1 +
        (s * star s) • single l l 1 := by sorry
