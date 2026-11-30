-- Prove2me | solution 1 for UpperTheory.V.Loc.R0.inv_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:33:48.707486+00:00
-- url     : https://prove2.me/submissions/dc9b8f13-082c-4cd2-abf6-7a13406eaa7e

import Mathlib
import Definitions.hex_8b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_BasisOfUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.R0
variable {Q E F B H : Type} [Field Q] [Field E] [Algebra Q E] [Field F] [Algebra Q F]
  [CommRing B] [Algebra Q B] [Algebra F B] [IsScalarTower Q F B]
namespace UpperTheory.V.Loc.R0
theorem _root_.solution [FiniteDimensional Q E] (a : H → B ≃ₐ[Q] B)
    (ha : ∀ b, (∀ g, a g b = b) → ∃ c : F, algebraMap F B c = b) (z : E ⊗[Q] B)
    (hz : ∀ g, (a g).toLinearMap.lTensor E z = z) :
    ∃ c : E ⊗[Q] F, (IsScalarTower.toAlgHom Q F B).toLinearMap.lTensor E c = z := by
  let b := Module.finBasis Q E
  let φ : Fin (finrank Q E) → E ⊗[Q] B →ₗ[Q] B := fun i =>
    (TensorProduct.lid Q B).toLinearMap ∘ₗ (b.coord i).rTensor B
  have h1 : ∀ y : E ⊗[Q] B, ∑ i, b i ⊗ₜ[Q] φ i y = y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul e c =>
      conv_rhs => rw [← b.sum_repr e, sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [φ, smul_tmul]
    | add x y hx hy => simp only [map_add, tmul_add, Finset.sum_add_distrib, hx, hy]
  have h2 : ∀ g i (y : E ⊗[Q] B), φ i ((a g).toLinearMap.lTensor E y) = a g (φ i y) := by
    intro g i y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul e c => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  choose c hc using fun i => ha (φ i z) fun g => by rw [← h2, hz]
  refine ⟨∑ i, b i ⊗ₜ[Q] c i, ?_⟩
  rw [← h1 z, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hc]
  rfl
end UpperTheory.V.Loc.R0
