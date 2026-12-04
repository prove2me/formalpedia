-- Prove2me | Theorems.hex_1a.hex_09.Thm_GlobalTheory_T_ramificationJumpSum_eq_sum_range
-- name    : GlobalTheory.T.ramificationJumpSum_eq_sum_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:19:04.602618+00:00
-- url     : https://prove2.me/theorems/1a09deca-558e-544a-87d8-cf1b149f3928
-- title:
--   T: ramification Jump Sum eq sum range
-- statement:
--   The T construction uses the ramification Jump Sum eq sum range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumEqSumRangeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumEqSumRangeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d3.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumEqSumRange
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumEqSumRangeStatement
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

theorem GlobalTheory.T.ramificationJumpSum_eq_sum_range : ∀ (G : Type) [Group G] (R : ℕ → Subgroup G) (A B : Subgroup G) (n : ℕ), Antitone R → (∀ t, t < n ↔ ¬ A ⊓ R t ≤ B) → jumpSum R A B = ∑ t ∈ Finset.range n, Nat.card ↥(A ⊓ R t) := by sorry
