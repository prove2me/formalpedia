-- Prove2me | Theorems.hex_28.hex_10.Thm_QuantumChannel_traceOutRight_le_traceOutRight
-- name    : QuantumChannel.traceOutRight_le_traceOutRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:58.092513+00:00
-- url     : https://prove2.me/theorems/2810fbef-b01d-50f4-bc39-3ff3d730108b
-- title:
--   Quantum Channel: trace Out Right le trace Out Right
-- statement:
--   The right partial trace is monotone for the operator order.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L514-L523
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/ChoiKraus.lean#L514-L523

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

theorem QuantumChannel.traceOutRight_le_traceOutRight
    {E : Type u} {F : Type v} [Qudit E] [Qudit F]
    {X Y : L (E ⊗[ℂ] F)} (hXY : X ≤ Y) :
    traceOutRight (ℋ₂ := E) (ℋ₃ := F) X ≤ traceOutRight (ℋ₂ := E) (ℋ₃ := F) Y := by sorry
