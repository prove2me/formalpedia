-- Prove2me | solution 1 for GlobalTheory.IsSymplecticBasis.mem_iff_repr_inl
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T11:21:22.366066+00:00
-- url     : https://prove2.me/submissions/1f139f11-4b19-4d45-a3c2-00ef6a2f9e08

import Mathlib
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_06.hex_e7.Thm_GlobalTheory_IsSymplecticBasisOfType_apply_right
import Theorems.hex_32.hex_92.Thm_GlobalTheory_IsSymplecticBasis_apply_right
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk


attribute [local simp] GlobalTheory.coe_symplecticGroupMap

set_option autoImplicit false
open Matrix Module Function
open private exists_symmetric_X_invertible_add_mul_of_ker_inter_eq_bot from
  Mathlib.LinearAlgebra.SymplecticGroup
open GlobalTheory
variable {R M l : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype l] [DecidableEq l]
  {B : LinearMap.BilinForm R M}
omit [DecidableEq l]
namespace GlobalTheory
namespace IsSymplecticBasis
theorem _root_.solution {b : Basis (l ⊕ l) R M} (hb : IsSymplecticBasis B b)
    {Q : Submodule R M} (hQ : ∀ x ∈ Q, ∀ y ∈ Q, B x y = 0) (h : ∀ i, b (.inr i) ∈ Q) (x : M) :
    x ∈ Q ↔ ∀ i, b.repr x (.inl i) = 0 := by
  refine ⟨fun hx i => by rw [← hb.apply_right, hQ _ hx _ (h i)], fun hx => ?_⟩
  rw [← b.sum_repr x, Fintype.sum_sum_type]
  simpa [hx] using Q.sum_mem fun i _ => Q.smul_mem _ (h i)
end IsSymplecticBasis
end GlobalTheory
