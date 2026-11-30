-- Prove2me | Theorems.hex_47.hex_3f.Thm_GlobalTheory_IwahoriNewtonTest_premises_model
-- name    : GlobalTheory.IwahoriNewtonTest.premises_model
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:03:42.832791+00:00
-- url     : https://prove2.me/theorems/473f276b-905b-5920-b4b4-4485479cc916
-- title:
--   Iwahori Newton Test: premises model
-- statement:
--   The Iwahori Newton Test construction uses the premises model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/PremisesModel.lean#L140-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/PremisesModel.lean#L140-L149

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_44.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_PremisesModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix
open GlobalTheory GlobalTheory.IwahoriNewtonTest

theorem GlobalTheory.IwahoriNewtonTest.premises_model :
    (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] ∧ (2 : ℤ_[2]) ≠ 0 ∧
    StrictAnti (![1, 0] : Fin 2 → ℕ) ∧
    (∀ i, IsUnit ((!![1, 1; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ_[2]) i i)) ∧
    (∀ i j, j < i → (2 : ℤ_[2]) ∣ (!![1, 1; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j) := by sorry
