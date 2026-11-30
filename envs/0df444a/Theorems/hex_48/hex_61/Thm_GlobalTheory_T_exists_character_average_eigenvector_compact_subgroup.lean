-- Prove2me | Theorems.hex_48.hex_61.Thm_GlobalTheory_T_exists_character_average_eigenvector_compact_subgroup
-- name    : GlobalTheory.T.exists_character_average_eigenvector_compact_subgroup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:26:51.745121+00:00
-- url     : https://prove2.me/theorems/48617b3a-4ee6-40ba-bcbd-8828418ca0f3
-- title:
--   T: exists character average eigenvector compact subgroup
-- statement:
--   The T construction uses the exists character average eigenvector compact subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCharacterAverageEigenvectorCompactSubgroupStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCharacterAverageEigenvectorCompactSubgroupStatement.lean#L6-L7

import Mathlib
import Definitions.hex_88.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharacterAverageEigenvectorCompactSubgroup
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_2c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharacterAverageEigenvectorCompactSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_character_average_eigenvector_compact_subgroup : ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ (H : Set G) (θ : G → ℂ), Datum H θ → ∀ w : V, ∃ R : Finset G, (1 : G) ∈ R ∧ (∀ j ∈ R, j ∈ H) ∧ IsEig π H θ (∑ j ∈ R, (θ j)⁻¹ • π j w) := by sorry
