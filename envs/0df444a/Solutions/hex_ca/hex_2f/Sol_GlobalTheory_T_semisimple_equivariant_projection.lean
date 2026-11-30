-- Prove2me | solution 1 for GlobalTheory.T.semisimple_equivariant_projection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:11:52.233808+00:00
-- url     : https://prove2.me/submissions/182b235f-605e-4533-a7c1-b1684df1fa6b

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjection
import Mathlib
import Definitions.hex_f1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjectionStatement
import Theorems.hex_4b.hex_36.Thm_GlobalTheory_exists_isotypic_projector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M], IsSemisimpleModule R M → ∀ x₀ : M, ∃ P : M →ₗ[R] M, P x₀ = x₀ ∧ (∀ v, P (P v) = P v) ∧ (∀ g : M →ₗ[R] M, ∀ v, P (g v) = g (P v)) ∧ ∀ (W : Submodule R M), x₀ ∈ W → ∀ a : R, (∀ u ∈ W, a • u = 0) → ∀ v, a • P v = 0 := by
  first | exact @GlobalTheory.exists_isotypic_projector | exact GlobalTheory.exists_isotypic_projector | (intros; apply GlobalTheory.exists_isotypic_projector <;> assumption)
end _root_.GlobalTheory.T
