-- Prove2me | Theorems.hex_28.hex_ef.Thm_QuantumChannel_cp_amplify
-- name    : QuantumChannel.cp_amplify
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:20.303278+00:00
-- url     : https://prove2.me/theorems/28efd28c-a4a6-56fa-8a21-7fba15088a41
-- title:
--   Quantum Channel: cp amplify
-- statement:
--   The Quantum Channel construction uses the cp amplify property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L285-L307
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L285-L307

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.cp_amplify
    (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    IsCompletelyPositive Φ → AmplificationPositive Φ := by sorry
