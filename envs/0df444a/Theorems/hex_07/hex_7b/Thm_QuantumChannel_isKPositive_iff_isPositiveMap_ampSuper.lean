-- Prove2me | Theorems.hex_07.hex_7b.Thm_QuantumChannel_isKPositive_iff_isPositiveMap_ampSuper
-- name    : QuantumChannel.isKPositive_iff_isPositiveMap_ampSuper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:36:02.91351+00:00
-- url     : https://prove2.me/theorems/077bad71-7048-5b44-bc71-11da6019c158
-- title:
--   Quantum Channel: is KPositive iff is Positive Map amp Super
-- statement:
--   The Quantum Channel construction uses the is KPositive iff is Positive Map amp Super property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L295-L319
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L295-L319

import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.isKPositive_iff_isPositiveMap_ampSuper
    (k : ℕ) (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    IsKPositive k Φ ↔ IsPositiveMap (ampSuper k Φ) := by sorry
