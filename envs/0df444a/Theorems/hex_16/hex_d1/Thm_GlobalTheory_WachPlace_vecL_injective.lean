-- Prove2me | Theorems.hex_16.hex_d1.Thm_GlobalTheory_WachPlace_vecL_injective
-- name    : GlobalTheory.WachPlace.vecL_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:58:55.688488+00:00
-- url     : https://prove2.me/theorems/16d103fb-3a0e-51f4-acab-5814f15a2da5
-- title:
--   Wach Place: vec L injective
-- statement:
--   The Wach Place construction uses the vec L injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L41-L42

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_97.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace
variable {F : Type} [Field F] {a b c : ℕ}

theorem GlobalTheory.WachPlace.vecL_injective : Function.Injective (vecL : (Fin a → F⟦X⟧) → _) := by sorry
