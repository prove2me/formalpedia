-- Prove2me | Theorems.hex_0c.hex_29.Thm_QuantumChannel_continuous_outerL
-- name    : QuantumChannel.continuous_outerL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:36.113152+00:00
-- url     : https://prove2.me/theorems/0c2903b7-704a-561a-8bcd-2cc1f0888c46
-- title:
--   Quantum Channel: continuous outer L
-- statement:
--   The Quantum Channel construction uses the continuous outer L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L506-L508
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/Channel/Basic.lean#L506-L508

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u

theorem QuantumChannel.continuous_outerL {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ] (u : ℋ) :
    Continuous (fun v : ℋ => (outer_product u v).toContinuousLinearMap) := by sorry
