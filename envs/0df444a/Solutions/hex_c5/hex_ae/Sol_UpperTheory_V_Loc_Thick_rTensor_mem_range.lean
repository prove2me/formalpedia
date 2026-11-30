-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.rTensor_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:22.744478+00:00
-- url     : https://prove2.me/submissions/117cdc1d-baa9-411b-9060-0b16b1a0c922

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
variable {π}
variable {A V : Type} [CommRing A] [Algebra Q A] [AddCommGroup V] [Module A V] [Module Q V] [IsScalarTower Q A V]
  {F P : Type} [Field F] [Algebra Q F] [CommRing P] [Algebra Q P] [Algebra F P] [IsScalarTower Q F P]
variable {A' V' : Type} [CommRing A'] [Algebra Q A'] [AddCommGroup V'] [Module A' V'] [Module Q V']
  [IsScalarTower Q A' V']
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution (p : V →ₗ[Q] V') (Φ : Submodule Q P) {y : V ⊗[Q] P}
    (hy : y ∈ LinearMap.range (AlgebraTensorModule.map (LinearMap.id : V →ₗ[A] V) Φ.subtype)) :
    p.rTensor P y ∈ LinearMap.range (AlgebraTensorModule.map (LinearMap.id : V' →ₗ[A'] V') Φ.subtype) := by
  obtain ⟨y, rfl⟩ := hy
  refine ⟨p.rTensor _ y, ?_⟩
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v b => simp
end UpperTheory.V.Loc.Thick
