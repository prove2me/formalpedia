-- Prove2me | Theorems.hex_0c.hex_62.Thm_GlobalTheory_T_ramificationJumpSum_mono_of_le
-- name    : GlobalTheory.T.ramificationJumpSum_mono_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:12.225751+00:00
-- url     : https://prove2.me/theorems/0c62e723-7de9-5cb6-848a-6f1b5861b832
-- title:
--   T: ramification Jump Sum mono of le
-- statement:
--   The T construction uses the ramification Jump Sum mono of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumMonoOfLeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumMonoOfLeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumMonoOfLe
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumMonoOfLeStatement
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

theorem GlobalTheory.T.ramificationJumpSum_mono_of_le : ∀ (G : Type) [Group G] (R : ℕ → Subgroup G) (A B C : Subgroup G), Antitone R → (∃ m, R m = ⊥) → (∀ t, A ⊓ R t ≤ C → A ⊓ R t ≤ B) → jumpSum R A B ≤ jumpSum R A C := by sorry
