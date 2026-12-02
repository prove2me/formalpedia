-- Prove2me | Theorems.hex_25.hex_b7.Thm_QuantumChannel_ampSuper_krausTerm_eq
-- name    : QuantumChannel.ampSuper_krausTerm_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:17.320654+00:00
-- url     : https://prove2.me/theorems/25b7e584-f3a4-5574-bef4-2013a20e22bc
-- title:
--   Quantum Channel: amp Super kraus Term eq
-- statement:
--   The Quantum Channel construction uses the amp Super kraus Term eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L217-L235
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/TensorModel.lean#L217-L235

import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.ampSuper_krausTerm_eq
    (k : ℕ) (V : ℋ₁ →ₗ[ℂ] ℋ₂) :
    ampSuper k (krausTerm V) = krausTerm (ampKrausFactor k V) := by sorry
