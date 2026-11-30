-- Prove2me | solution 1 for GlobalTheory.T.exists_idempotent_separability_average
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:23:35.927916+00:00
-- url     : https://prove2.me/submissions/4c2fba14-9622-49bb-804e-3e4eb743636b

import Mathlib
import Definitions.hex_4c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSeparabilityAverage
import Mathlib
import Definitions.hex_f4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSeparabilityAverageStatement
import Theorems.hex_b9.hex_5c.Thm_GlobalTheory_SepAverage_exists_idempotent_average


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C O : Type) [CommRing C] [Ring O] (I : Ideal C), I ^ 2 = ⊥ → ∀ (N : ℤ) (k : ℕ) (x y : Fin k → O), ∑ j, x j * y j = (N : O) → (∀ c : O, ∑ j, (c * x j) ⊗ₜ[ℤ] y j = ∑ j, x j ⊗ₜ[ℤ] (y j * c)) → IsUnit (N : C) → ∀ (H : Type*) [AddCommGroup H] [Module C H] (ρ : O →+* Module.End C H) (ε : Module.End C H), ε * ε = ε → (∀ c, ρ c * ε = ε * ρ c) → ∀ F : Submodule C H, I • ⊤ ≤ F → (∀ c, ∀ x ∈ F, ρ c x ∈ F) → (∀ x ∈ F, ε x ∈ F) → (∃ E' M : Submodule C H, IsCompl E' M ∧ E' ⊔ I • ⊤ = F) → ∃ π : Module.End C H, π * π = π ∧ (∀ c, ρ c * π = π * ρ c) ∧ π * ε = π ∧ ε * π = π ∧ (∀ z, ε z = z → z - π z ∈ F) ∧ (∀ z ∈ F, ε z = z → π z ∈ I • (⊤ : Submodule C H)) := by
  first | exact @GlobalTheory.SepAverage.exists_idempotent_average | exact GlobalTheory.SepAverage.exists_idempotent_average | (intros; apply GlobalTheory.SepAverage.exists_idempotent_average <;> assumption)
end _root_.GlobalTheory.T
