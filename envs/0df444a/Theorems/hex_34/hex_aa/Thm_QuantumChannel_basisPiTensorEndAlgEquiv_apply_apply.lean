-- Prove2me | Theorems.hex_34.hex_aa.Thm_QuantumChannel_basisPiTensorEndAlgEquiv_apply_apply
-- name    : QuantumChannel.basisPiTensorEndAlgEquiv_apply_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:11.910379+00:00
-- url     : https://prove2.me/theorems/34aa6307-660c-5d46-8828-40ae79cf1587
-- title:
--   Quantum Channel: basis Pi Tensor End Alg Equiv apply apply
-- statement:
--   The Quantum Channel construction uses the basis Pi Tensor End Alg Equiv apply apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L105-L111
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L105-L111

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.basisPiTensorEndAlgEquiv_apply_apply
    (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ ℋ₁)
    (A : L (DS n ℋ₂)) (z : ℋ₂ ⊗[ℂ] ℋ₁) :
    basisPiTensorEndAlgEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) n b A z =
      basisPiTensorLinearIsometryEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) n b
        (A ((basisPiTensorLinearIsometryEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂) n b).symm z)) := by sorry
