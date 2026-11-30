-- Prove2me | solution 1 for GlobalTheory.OneTensorExistence.exists_one_tmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:25:59.220685+00:00
-- url     : https://prove2.me/submissions/cfd9baa7-e8c0-4bd1-9aaa-bea6b19e96f2

import Mathlib
import Definitions.hex_cd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OneTensorExistence
open TensorProduct
namespace GlobalTheory.OneTensorExistence
theorem _root_.solution (A : Type) [CommRing A] [IsLocalRing A] (Λ : Type) [Ring Λ]
    [Algebra A Λ] (z : TensorProduct A (IsLocalRing.ResidueField A) Λ) :
    ∃ y : Λ, (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] y = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
  | tmul k l =>
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective k
    refine ⟨a • l, ?_⟩
    rw [← TensorProduct.smul_tmul, ← IsLocalRing.ResidueField.algebraMap_eq,
      Algebra.algebraMap_eq_smul_one]
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, TensorProduct.tmul_add _ _ _⟩
end GlobalTheory.OneTensorExistence
