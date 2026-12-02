-- Prove2me | Theorems.hex_0e.hex_8c.Thm_QuantumChannel_cp_traceOutRight
-- name    : QuantumChannel.cp_traceOutRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:50.241426+00:00
-- url     : https://prove2.me/theorems/0e8c39aa-24ba-51a7-bbd9-1d03773b34d0
-- title:
--   Quantum Channel: cp trace Out Right
-- statement:
--   The Quantum Channel construction uses the cp trace Out Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L502-L510
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L502-L510

import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_13.hex_62.Def_Quantum_QuantumMechanics_Channel_ChoiKraus
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem QuantumChannel.cp_traceOutRight
    {κ : Type*} [DecidableEq κ] [Fintype κ]
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    (b : OrthonormalBasis κ ℂ F) :
    IsCompletelyPositive (traceOutRight (ℋ₂ := E) (ℋ₃ := F)) := by sorry
