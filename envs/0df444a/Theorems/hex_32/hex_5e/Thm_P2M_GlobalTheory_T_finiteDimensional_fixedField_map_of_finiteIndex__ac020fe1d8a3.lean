-- Prove2me | Theorems.hex_32.hex_5e.Thm_P2M_GlobalTheory_T_finiteDimensional_fixedField_map_of_finiteIndex__ac020fe1d8a3
-- name    : P2M_GlobalTheory_T_finiteDimensional_fixedField_map_of_finiteIndex__ac020fe1d8a3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:51:36.859223+00:00
-- url     : https://prove2.me/theorems/325e4b23-c9df-46c2-ae5f-b41b5f53fdc7
-- title:
--   P2 M Global Theory T finite Dimensional fixed Field map of finite Index  ac020fe1d8a3: P2 M Global Theory T finite Dimensional fixed Field map of finite Index  ac020fe1d8a3
-- statement:
--   The P2 M Global Theory T finite Dimensional fixed Field map of finite Index  ac020fe1d8a3 construction uses the P2 M Global Theory T finite Dimensional fixed Field map of finite Index  ac020fe1d8a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalFixedFieldMapOfFiniteIndexStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalFixedFieldMapOfFiniteIndexStatement.lean#L5-L6

import Mathlib
import Definitions.hex_10.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalFixedFieldMapOfFiniteIndex
import Mathlib
import Definitions.hex_41.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalFixedFieldMapOfFiniteIndexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finiteDimensional_fixedField_map_of_finiteIndex__ac020fe1d8a3 : ∀ {F E : Type} [Field F] [Field E] [Algebra F E] (G : Type) [Group G] (act : G →* (E ≃ₐ[F] E)) (N : Subgroup G), N.FiniteIndex → (∀ x : E, (∀ g, act g x = x) → x ∈ (⊥ : IntermediateField F E)) → FiniteDimensional F (IntermediateField.fixedField (N.map act)) := by sorry

alias «GlobalTheory».«T».«finiteDimensional_fixedField_map_of_finiteIndex'» := P2M_GlobalTheory_T_finiteDimensional_fixedField_map_of_finiteIndex__ac020fe1d8a3
