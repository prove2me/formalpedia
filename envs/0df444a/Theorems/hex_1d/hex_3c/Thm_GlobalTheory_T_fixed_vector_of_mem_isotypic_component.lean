-- Prove2me | Theorems.hex_1d.hex_3c.Thm_GlobalTheory_T_fixed_vector_of_mem_isotypic_component
-- name    : GlobalTheory.T.fixed_vector_of_mem_isotypic_component
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:34:43.701818+00:00
-- url     : https://prove2.me/theorems/1d3c2486-42a0-49b0-bb82-c63214ba07c7
-- title:
--   T: fixed vector of mem isotypic component
-- statement:
--   The T construction uses the fixed vector of mem isotypic component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedVectorOfMemIsotypicComponentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedVectorOfMemIsotypicComponentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedVectorOfMemIsotypicComponent
import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_ea.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedVectorOfMemIsotypicComponentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2 Formalism.AUTREP ReciprocityTheory.Aut NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fixed_vector_of_mem_isotypic_component : ∀ {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GQ L n) W) (S : Submodule ℂ (GAf L n → W)) (K : Set (GAf L n)), NG.IsIrrRep ρ S → ∀ f ∈ NG.isoTyp ρ S, f ≠ 0 → (∀ κ ∈ K, NG.rt L n κ f = f) → ∃ f' ∈ S, f' ≠ 0 ∧ ∀ κ ∈ K, NG.rt L n κ f' = f' := by sorry
