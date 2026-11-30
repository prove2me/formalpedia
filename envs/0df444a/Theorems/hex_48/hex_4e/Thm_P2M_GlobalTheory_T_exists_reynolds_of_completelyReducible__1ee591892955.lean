-- Prove2me | Theorems.hex_48.hex_4e.Thm_P2M_GlobalTheory_T_exists_reynolds_of_completelyReducible__1ee591892955
-- name    : P2M_GlobalTheory_T_exists_reynolds_of_completelyReducible__1ee591892955
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:11:16.692061+00:00
-- url     : https://prove2.me/theorems/484e986c-9f85-5015-bbe6-0fee2c458858
-- title:
--   P2 M Global Theory T exists reynolds of completely Reducible  1ee591892955: P2 M Global Theory T exists reynolds of completely Reducible  1ee591892955
-- statement:
--   The P2 M Global Theory T exists reynolds of completely Reducible  1ee591892955 construction uses the P2 M Global Theory T exists reynolds of completely Reducible  1ee591892955 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsReynoldsOfCompletelyReducibleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsReynoldsOfCompletelyReducibleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_62.hex_01.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsReynoldsOfCompletelyReducible
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_02.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsReynoldsOfCompletelyReducibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_reynolds_of_completelyReducible__1ee591892955 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (S : Set (V →ₗ[ℂ] V)), (∀ U : Submodule ℂ V, (∀ s ∈ S, ∀ v ∈ U, s v ∈ U) → ∃ U' : Submodule ℂ V, (∀ s ∈ S, ∀ v ∈ U', s v ∈ U') ∧ IsCompl U U') → ∃ Rey : V →ₗ[ℂ] V, (∀ v, ∀ s ∈ S, s (Rey v) = Rey v) ∧ (∀ v, (∀ s ∈ S, s v = v) → Rey v = v) ∧ (∀ v, ∀ s ∈ S, Rey (s v) = Rey v) ∧ (∀ v, v - Rey v ∈ Submodule.span ℂ {x | ∃ s ∈ S, ∃ w, x = s w - w}) ∧ (∀ T : V →ₗ[ℂ] V, (∀ s ∈ S, ∀ v, T (s v) = s (T v)) → ∀ v, Rey (T v) = T (Rey v)) ∧ ∀ U : Submodule ℂ V, (∀ s ∈ S, ∀ v ∈ U, s v ∈ U) → ∀ v ∈ U, Rey v ∈ U := by sorry

alias «GlobalTheory».«T».«exists_reynolds_of_completelyReducible'» := P2M_GlobalTheory_T_exists_reynolds_of_completelyReducible__1ee591892955
