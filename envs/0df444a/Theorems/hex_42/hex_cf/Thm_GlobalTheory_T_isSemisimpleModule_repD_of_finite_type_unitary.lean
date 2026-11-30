-- Prove2me | Theorems.hex_42.hex_cf.Thm_GlobalTheory_T_isSemisimpleModule_repD_of_finite_type_unitary
-- name    : GlobalTheory.T.isSemisimpleModule_repD_of_finite_type_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:26:55.764467+00:00
-- url     : https://prove2.me/theorems/42cf3f54-0338-5740-bc23-92c3dbc810a8
-- title:
--   T: is Semisimple Module rep D of finite type unitary
-- statement:
--   The T construction uses the is Semisimple Module rep D of finite type unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeVectorMatrixCoefficientsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeVectorMatrixCoefficientsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficients
import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_f8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficientsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSemisimpleModule_repD_of_finite_type_unitary : ∀ (G : Type) [Group G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (h1 : (1 : G) ∈ K) (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K), (∀ k ∈ K, k⁻¹ ∈ K) → ∀ (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D), (∀ x ∈ D, ∃ (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ), LinearIndependent ℂ b ∧ (∀ i, b i ∈ D) ∧ x ∈ Submodule.span ℂ (Set.range b) ∧ (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) ∧ (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ)) → IsSemisimpleModule (MonoidAlgebra ℂ (subK K h1 hmul)) (repD ρ D K h1 hmul hst).asModule := by sorry
