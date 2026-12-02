-- Prove2me | Theorems.hex_2c.hex_2d.Thm_QuantumChannel_basisPiTensorLinearIsometryEquiv_symm_tmul
-- name    : QuantumChannel.basisPiTensorLinearIsometryEquiv_symm_tmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:11.260166+00:00
-- url     : https://prove2.me/theorems/2c2d8755-0454-59ee-bacc-04d0f974b892
-- title:
--   Quantum Channel: basis Pi Tensor Linear Isometry Equiv symm tmul
-- statement:
--   The Quantum Channel construction uses the basis Pi Tensor Linear Isometry Equiv symm tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L97-L103
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L97-L103

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.basisPiTensorLinearIsometryEquiv_symm_tmul
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ ℋ₁) (i : Fin n) (x : ℋ₂) :
    (basisPiTensorLinearIsometryEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) n b).symm (x ⊗ₜ[ℂ] b i) =
      dsIncl n ℋ₂ i x := by sorry
