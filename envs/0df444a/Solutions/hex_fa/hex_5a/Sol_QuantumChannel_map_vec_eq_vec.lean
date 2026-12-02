-- Prove2me | solution 1 for QuantumChannel.map_vec_eq_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:46:47.844303+00:00
-- url     : https://prove2.me/submissions/53790483-e64d-44bc-94bd-13396685c0ad

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Theorems.hex_83.hex_f5.Thm_QuantumChannel_dualTensorHomEquiv_symm_map
import Theorems.hex_4c.hex_8a.Thm_QuantumChannel_comp_dual_equiv_symm_eq
import Theorems.hex_42.hex_87.Thm_QuantumChannel_dual_equiv_symm_eq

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
theorem _root_.solution (b : Module.Basis ι ℂ ℋ₂)
  (A : L ℋ₁) (B : L ℋ₂) (K : ℋ₂ →ₗ[ℂ] ℋ₁) :
  (TensorProduct.map A B) (vec b K) = vec b (A ∘ₗ K ∘ₗ (l_transpose b B)) := by
  simp only [vec, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [map_comm]
  congr 1
  rw [map_map]
  simp only [LinearMap.comp_id]
  nth_rw 2 [dual_equiv_symm_eq]
  rw [(by simp : LinearMap.id = LinearMap.id ∘ₗ LinearMap.id), map_comp]
  rw [comp_dual_equiv_symm_eq]
  rw [(by simp : A = LinearMap.id ∘ₗ A), map_comp]
  simp only [LinearMap.coe_comp, Function.comp_apply]
  congr 1
  rw [dualTensorHomEquiv_symm_map, dualTensorHomEquiv_symm_map]
  rfl
end QuantumChannel
