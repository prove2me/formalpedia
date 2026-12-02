-- Prove2me | solution 1 for QuantumChannel.matrixUnit_apply_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:46.660151+00:00
-- url     : https://prove2.me/submissions/1c39d93b-41f2-47f7-8406-909aa0216f13

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel

set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ ℋ₁)
    (i j k : Fin n) :
    outer_product (b j) (b i) (b k) = if j = k then b i else 0 := by
  by_cases h : j = k
  · subst h
    simp [outer_product, dualTensorHom_apply]
  · simp [outer_product, dualTensorHom_apply, h]
end QuantumChannel
