-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HopfCount.point_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:17:35.446787+00:00
-- url     : https://prove2.me/submissions/18b906ea-0799-4948-87a7-8d806e4eb548

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_72.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusStableSubspaceElementStatement
import Definitions.hex_15.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubspaceContainsUnitStatement
import Definitions.hex_0d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRankStatement
import Definitions.hex_e7.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRankStatement
import Definitions.hex_41.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndepStatement
import Definitions.hex_73.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairing
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HopfCount
open Coalgebra GlobalTheory WithConv
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
  [Module.Finite k A]
namespace GlobalTheory.CompanionTheory.Ar.HopfCount
theorem _root_.solution (x : CartierDual k A →ₐ[k] k) :
    ∃ g : A, IsUnit g ∧ ∀ w : CartierDual k A, x w = w g := by
  let X : CartierDual k (CartierDual k A) := toConv x.toLinearMap
  let g : A := (CartierDual.bidual k A).symm X
  have hg : ∀ w : CartierDual k A, x w = w g := fun w => by
    rw [CartierDual.apply_bidual_symm]; rfl
  refine ⟨g, ?_, hg⟩
  have h1 : comul (R := k) g = g ⊗ₜ[k] g := by
    refine CartierDual.tensor_eq_of_forall_pair fun φ ψ => ?_
    rw [← CartierDual.mul_apply, CartierDual.pair_tmul_tmul, ← hg, ← hg, ← hg, map_mul]
  have h2 : counit (R := k) g = 1 := by
    rw [← CartierDual.one_apply, ← hg, map_one]
  have h3 := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) g
  rw [h1, h2] at h3
  simp at h3
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h3)
end GlobalTheory.CompanionTheory.Ar.HopfCount
