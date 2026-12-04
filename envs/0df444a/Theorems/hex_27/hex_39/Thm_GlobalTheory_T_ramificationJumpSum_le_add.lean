-- Prove2me | Theorems.hex_27.hex_39.Thm_GlobalTheory_T_ramificationJumpSum_le_add
-- name    : GlobalTheory.T.ramificationJumpSum_le_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:41.615581+00:00
-- url     : https://prove2.me/theorems/27392b7b-7c15-59ee-93db-174ec45a1b58
-- title:
--   T: ramification Jump Sum le add
-- statement:
--   The T construction uses the ramification Jump Sum le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumLeAddStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumLeAddStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumLeAdd
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumLeAddStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ramificationJumpSum_le_add : ∀ (G : Type) [Group G] (R : ℕ → Subgroup G) (A B C : Subgroup G), Antitone R → (∃ m, R m = ⊥) → B ≤ A → jumpSum R A C ≤ jumpSum R A B + jumpSum R B C := by sorry
