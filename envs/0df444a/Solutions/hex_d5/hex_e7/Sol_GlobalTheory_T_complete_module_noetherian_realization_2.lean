-- Prove2me | solution 2 for GlobalTheory.T.complete_module_noetherian_realization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:07.832518+00:00
-- url     : https://prove2.me/submissions/66c7af53-8b2b-4671-b209-cedcb85774fd

import Mathlib
import Definitions.hex_67.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompleteModuleNoetherianRealization
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_35.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompleteModuleNoetherianRealizationStatement
import Theorems.hex_7c.hex_b3.Thm_GlobalTheory_CompanionTheory_GE_CompletionTower_exists_completion_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B : Type} [CommRing B] [IsNoetherianRing B] (I : Ideal B) {N : Type} [AddCommGroup N] [Module B N] [Module.Finite B N] (T : ℕ → Submodule B N), (∀ n, I ^ (n + 1) • (⊤ : Submodule B N) ≤ T n) → (∀ n, T n = T (n + 1) ⊔ I ^ (n + 1) • (⊤ : Submodule B N)) → ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (_ : Algebra B R) (M : Type) (_ : AddCommGroup M) (_ : Module R M) (_ : Module B M) (_ : IsScalarTower B R M) (_ : Module.Finite R M) (μ : N →ₗ[B] M), I.map (algebraMap B R) ≤ Ideal.jacobson ⊥ ∧ Submodule.span R (Set.range μ) = ⊤ ∧ ∀ n e, e ∈ T n ↔ μ e ∈ (I ^ (n + 1) • ⊤ : Submodule B M) := by
  first | exact @GlobalTheory.CompanionTheory.GE.CompletionTower.exists_completion_tower | exact GlobalTheory.CompanionTheory.GE.CompletionTower.exists_completion_tower | (intros; apply GlobalTheory.CompanionTheory.GE.CompletionTower.exists_completion_tower <;> assumption)
end _root_.GlobalTheory.T
