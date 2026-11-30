-- Prove2me | solution 1 for GlobalTheory.fractionRing_tensor_eq_zero_of_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:18:22.701149+00:00
-- url     : https://prove2.me/submissions/6ef5e328-dc1f-472a-9d6b-0bbb59a85f8d

import Mathlib
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPointsSeparate
import Theorems.hex_07.hex_81.Thm_GlobalTheory_exists_smul_eq_one_tmul_of_isFractionRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (C' : Type) [CommRing C'] [Algebra R C']
    (h' : ∀ a : C', (∀ ψ : C' →ₐ[R] K, ψ a = 0) → a = 0) (w : K ⊗[R] C')
    (hw : ∀ ψ : C' →ₐ[R] K, Algebra.TensorProduct.productMap (AlgHom.id R K) ψ w = 0) :
    w = 0 := by
  obtain ⟨s, hs, c, hc⟩ := exists_smul_eq_one_tmul_of_isFractionRing R K C' w
  have hc0 : c = 0 := by
    apply h'
    intro ψ
    have h1 := congrArg (Algebra.TensorProduct.productMap (AlgHom.id R K) ψ) hc
    rw [map_smul, hw ψ, smul_zero] at h1
    simpa using h1.symm
  have hsK : algebraMap R K s ≠ 0 := by simpa using hs
  rw [hc0, TensorProduct.tmul_zero, ← algebraMap_smul K s w] at hc
  exact (smul_eq_zero.mp hc).resolve_left hsK
end GlobalTheory
