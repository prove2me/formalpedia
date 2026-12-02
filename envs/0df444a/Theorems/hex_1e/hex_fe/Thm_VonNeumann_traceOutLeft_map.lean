-- Prove2me | Theorems.hex_1e.hex_fe.Thm_VonNeumann_traceOutLeft_map
-- name    : VonNeumann.traceOutLeft_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:04.652801+00:00
-- url     : https://prove2.me/theorems/1efe5b75-75c5-5e11-b0ec-961c910ed167
-- title:
--   Von Neumann: trace Out Left map
-- statement:
--   The left partial trace of an elementary tensor endomorphism.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/StateTensor.lean#L48-L50
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/VonNeumann/StateTensor.lean#L48-L50

import Definitions.hex_94.hex_46.Def_Quantum_QuantumEntropy_VonNeumann_Basic
import Definitions.hex_6d.hex_e5.Def_Quantum_QuantumEntropy_VonNeumann_TensorLog
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]

theorem VonNeumann.traceOutLeft_map (P : L ℋ₁) (Q : L ℋ₂) :
    QuantumChannel.traceOutLeft (TensorProduct.map P Q) = Tr P • Q := by sorry
