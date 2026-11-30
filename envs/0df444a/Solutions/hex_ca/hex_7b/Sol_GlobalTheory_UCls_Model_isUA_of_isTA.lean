-- Prove2me | solution 1 for GlobalTheory.UCls.Model.isUA_of_isTA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:52.150845+00:00
-- url     : https://prove2.me/submissions/06dae361-322c-41ef-803c-e1a468ba1b0d

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E)) (M : ℕ)
namespace GlobalTheory.UCls.Model
theorem _root_.solution (G : Matrix (Fin 1) (Fin 1) E) {t : RA F E} (ht : IsTA c t) : IsUA c G !![t] := by
  refine ⟨by simpa using IsUnit.of_mul_eq_one _ ht, fun x y => ?_⟩
  unfold IsTA at ht
  simp only [hermA, Finset.univ_unique, Finset.sum_singleton, mulVec, dotProduct, Fin.default_eq_zero, of_apply,
    cons_val', cons_val_fin_one, map_mul]
  linear_combination (x 0 * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] G 0 0 *
    sg (FiniteAdeleRing (𝓞 F) F) c (y 0)) * ht
end GlobalTheory.UCls.Model
