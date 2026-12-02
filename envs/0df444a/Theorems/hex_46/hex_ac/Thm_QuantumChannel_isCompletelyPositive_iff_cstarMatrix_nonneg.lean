-- Prove2me | Theorems.hex_46.hex_ac.Thm_QuantumChannel_isCompletelyPositive_iff_cstarMatrix_nonneg
-- name    : QuantumChannel.isCompletelyPositive_iff_cstarMatrix_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:39.895782+00:00
-- url     : https://prove2.me/theorems/46ac99c3-94c1-5177-9958-f2bc553d415a
-- title:
--   Quantum Channel: is Completely Positive iff cstar Matrix nonneg
-- statement:
--   Source: John Watrous, "The Theory of Quantum Information" (Cambridge University Press, 2018),
--   chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L118-L128
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/AmplificationCore.lean#L118-L128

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

theorem QuantumChannel.isCompletelyPositive_iff_cstarMatrix_nonneg
    (Φ : (L ℋ₁) →ₗ[ℂ] (L ℋ₂)) :
    IsCompletelyPositive Φ ↔
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (L ℋ₁)),
        0 ≤ M → 0 ≤ M.map Φ := by sorry
