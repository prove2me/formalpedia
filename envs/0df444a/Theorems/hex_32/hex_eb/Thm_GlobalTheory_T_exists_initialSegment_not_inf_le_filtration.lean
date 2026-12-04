-- Prove2me | Theorems.hex_32.hex_eb.Thm_GlobalTheory_T_exists_initialSegment_not_inf_le_filtration
-- name    : GlobalTheory.T.exists_initialSegment_not_inf_le_filtration
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:48:19.92471+00:00
-- url     : https://prove2.me/theorems/32eb872e-9c71-5fe4-8b74-df834655b7c4
-- title:
--   T: exists initial Segment not inf le filtration
-- statement:
--   The T construction uses the exists initial Segment not inf le filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInitialSegmentNotInfLeFiltrationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInitialSegmentNotInfLeFiltrationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_98.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInitialSegmentNotInfLeFiltration
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_fa.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInitialSegmentNotInfLeFiltrationStatement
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

theorem GlobalTheory.T.exists_initialSegment_not_inf_le_filtration : ∀ (G : Type) [Group G] (R : ℕ → Subgroup G) (A B : Subgroup G), Antitone R → (∃ m, R m = ⊥) → ∃ n : ℕ, ∀ t, t < n ↔ ¬ A ⊓ R t ≤ B := by sorry
