-- Prove2me | Theorems.hex_03.hex_47.Thm_QuantumChannel_hasRankKraus_of_amplificationPositive
-- name    : QuantumChannel.hasRankKraus_of_amplificationPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:17.621378+00:00
-- url     : https://prove2.me/theorems/03479660-86c7-5ecb-b54f-817381a9e71b
-- title:
--   Quantum Channel: has Rank Kraus of amplification Positive
-- statement:
--   The Quantum Channel construction uses the has Rank Kraus of amplification Positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L279-L283
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Equivalence.lean#L279-L283

import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.hasRankKraus_of_amplificationPositive
    (b : Module.Basis ι ℂ ℋ₁) (Φ : T ℋ₁ ℋ₂) :
    AmplificationPositive Φ → HasRankKraus b Φ := by sorry
