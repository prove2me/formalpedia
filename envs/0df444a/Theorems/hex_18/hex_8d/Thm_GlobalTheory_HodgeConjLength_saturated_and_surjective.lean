-- Prove2me | Theorems.hex_18.hex_8d.Thm_GlobalTheory_HodgeConjLength_saturated_and_surjective
-- name    : GlobalTheory.HodgeConjLength.saturated_and_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:26.066374+00:00
-- url     : https://prove2.me/theorems/188d5d35-4d46-5ea6-9eae-d35a03894699
-- title:
--   Hodge Conj Length: saturated and surjective
-- statement:
--   The Hodge Conj Length construction uses the saturated and surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L244-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L244-L408

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength

theorem GlobalTheory.HodgeConjLength.saturated_and_surjective : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (σ : R →+* R), (∀ r, σ r = r ^ p) → ∀ (D D₁ E E₁ : Type) [AddCommGroup D] [Module R D] [AddCommGroup D₁] [Module R D₁] [AddCommGroup E] [Module R E] [AddCommGroup E₁] [Module R E₁] [Module.Free R D] [Module.Finite R D] [Module.Free R E] [Module.Finite R E] (W : Submodule R D) (U : Submodule R E) (i : D →ₛₗ[σ] D₁) (j : E →ₛₗ[σ] E₁) (F : D₁ →ₗ[R] D) (V : D →ₗ[R] D₁) (F' : E₁ →ₗ[R] E) (V' : E →ₗ[R] E₁) (φ : E →ₗ[R] D) (φ₁ : E₁ →ₗ[R] D₁), (∀ (r : R) (x : D), r ≠ 0 → r • x ∈ W → x ∈ W) → (∀ (r : R) (x : E), r ≠ 0 → r • x ∈ U → x ∈ U) → (∀ (n : ℕ) (b : Module.Basis (Fin n) R D), LinearIndependent R (fun k => i (b k)) ∧ Submodule.span R (Set.range fun k => i (b k)) = ⊤) → (∀ (n : ℕ) (b : Module.Basis (Fin n) R E), LinearIndependent R (fun k => j (b k)) ∧ Submodule.span R (Set.range fun k => j (b k)) = ⊤) → LinearMap.ker F = Submodule.span R (i '' (W : Set D)) → LinearMap.range V = Submodule.span R (i '' (W : Set D)) → LinearMap.ker V = LinearMap.range F → LinearMap.ker F' = Submodule.span R (j '' (U : Set E)) → LinearMap.range V' = Submodule.span R (j '' (U : Set E)) → LinearMap.ker V' = LinearMap.range F' → (∀ x, φ₁ (j x) = i (φ x)) → (∀ x, φ (F' x) = F (φ₁ x)) → (∀ x, φ₁ (V' x) = V (φ x)) → (∀ x ∈ U, φ x ∈ W) → (∀ x ∈ U, φ x = 0 → x = 0) → (∀ x : D, ∃ r : R, r ≠ 0 ∧ r • x ∈ LinearMap.range φ ⊔ W) → (∀ (r : R) (w : D), r ≠ 0 → w ∈ W → r • w ∈ U.map φ → w ∈ U.map φ) ∧ LinearMap.range φ ⊔ W = ⊤ := by sorry
