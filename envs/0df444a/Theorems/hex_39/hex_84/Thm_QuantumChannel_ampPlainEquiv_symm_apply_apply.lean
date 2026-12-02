-- Prove2me | Theorems.hex_39.hex_84.Thm_QuantumChannel_ampPlainEquiv_symm_apply_apply
-- name    : QuantumChannel.ampPlainEquiv_symm_apply_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:31.052262+00:00
-- url     : https://prove2.me/theorems/39849ec0-19fe-57e5-997f-a3d9961efff5
-- title:
--   Quantum Channel: amp Plain Equiv symm apply apply
-- statement:
--   The Quantum Channel construction uses the amp Plain Equiv symm apply apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L562-L573
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L562-L573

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

theorem QuantumChannel.ampPlainEquiv_symm_apply_apply
    (k : ℕ) (ℋ : Type*) [Qudit ℋ]
    (N : CStarMatrix (Fin k) (Fin k) (L ℋ))
    (i j : Fin k) (x : ℋ) :
    ampPlainEquiv k ℋ ((ampCStarEquiv k ℋ).symm N) i j x = N i j x := by sorry
