-- Prove2me | solution 1 for QuantumChannel.conjugate_kraus_expansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:47:58.340151+00:00
-- url     : https://prove2.me/submissions/00fbaa98-c897-4fa5-948c-df6a7662a8c8

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Theorems.hex_d3.hex_68.Thm_QuantumChannel_conjugateEnd_krausToStinespringOperator_apply_single_tmul
import Theorems.hex_d5.hex_b9.Thm_QuantumChannel_ite_tmul_zero_left


set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    {κ : Type u} [DecidableEq κ] [Fintype κ]
    (A : κ → (ℋ₁ →ₗ[ℂ] ℋ₂)) (X : L ℋ₁) :
    conjugateEnd (TensorProduct.comm ℂ ℋ₂ (EuclideanSpace ℂ κ))
      (((krausToStinespringOperator (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) A).comp X).comp
        (LinearMap.adjoint (krausToStinespringOperator (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) A))) =
      ∑ a : κ, ∑ b : κ,
        (endomorphismTensorEquiv (ℋ₁ := EuclideanSpace ℂ κ) (ℋ₂ := ℋ₂)).symm
          ((outer_product (EuclideanSpace.basisFun κ ℂ b) (EuclideanSpace.basisFun κ ℂ a)) ⊗ₜ[ℂ]
            ((A a).comp (X.comp (LinearMap.adjoint (A b))))) := by
  classical
  apply TensorProduct.ext'
  intro z y
  rw [← (EuclideanSpace.basisFun κ ℂ).sum_repr' z]
  simp_rw [TensorProduct.sum_tmul]
  simp_rw [← TensorProduct.smul_tmul']
  simp [map_sum, map_smul,
    conjugateEnd_krausToStinespringOperator_apply_single_tmul,
    endomorphismTensorEquiv_symm_outer_product_apply, EuclideanSpace.basisFun_apply]
  simp [outer_product_eq_rankOne, EuclideanSpace.inner_single_left, ite_tmul_zero_left]
end QuantumChannel
