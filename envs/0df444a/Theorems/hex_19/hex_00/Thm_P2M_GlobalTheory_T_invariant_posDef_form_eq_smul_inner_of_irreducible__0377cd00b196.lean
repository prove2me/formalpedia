-- Prove2me | Theorems.hex_19.hex_00.Thm_P2M_GlobalTheory_T_invariant_posDef_form_eq_smul_inner_of_irreducible__0377cd00b196
-- name    : P2M_GlobalTheory_T_invariant_posDef_form_eq_smul_inner_of_irreducible__0377cd00b196
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:11.456122+00:00
-- url     : https://prove2.me/theorems/19004625-f629-5c4d-ac4b-4eb4e068d652
-- title:
--   P2 M Global Theory T invariant pos Def form eq smul inner of irreducible  0377cd00b196: P2 M Global Theory T invariant pos Def form eq smul inner of irreducible  0377cd00b196
-- statement:
--   The P2 M Global Theory T invariant pos Def form eq smul inner of irreducible  0377cd00b196 construction uses the P2 M Global Theory T invariant pos Def form eq smul inner of irreducible  0377cd00b196 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvariantPosDefFormEqSmulInnerOfIrreducibleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InvariantPosDefFormEqSmulInnerOfIrreducibleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantPosDefFormEqSmulInnerOfIrreducible
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantPosDefFormEqSmulInnerOfIrreducibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_invariant_posDef_form_eq_smul_inner_of_irreducible__0377cd00b196 : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (I : Type) (π : I → (W →L[ℂ] W)) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ), (∀ i v, ‖π i v‖ = ‖v‖) → (∀ S : Submodule ℂ W, (∀ i, ∀ v ∈ S, π i v ∈ S) → S = ⊥ ∨ S = ⊤) → (∀ i x y, B (π i x) (π i y) = B x y) → (∀ x y, B y x = star (B x y)) → (∀ x, x ≠ 0 → 0 < (B x x).re) → ∃ c : ℝ, 0 < c ∧ (Nontrivial W → ∀ x y, B x y = c * ⟪x, y⟫_ℂ) := by sorry

alias «GlobalTheory».«T».«invariant_posDef_form_eq_smul_inner_of_irreducible'» := P2M_GlobalTheory_T_invariant_posDef_form_eq_smul_inner_of_irreducible__0377cd00b196
