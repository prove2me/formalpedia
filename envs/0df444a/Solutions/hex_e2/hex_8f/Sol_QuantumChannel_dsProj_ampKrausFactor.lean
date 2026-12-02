-- Prove2me | solution 1 for QuantumChannel.dsProj_ampKrausFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:37:46.287361+00:00
-- url     : https://prove2.me/submissions/2253aaa8-62d0-4956-b5f4-6609365a1bf5

import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_3e.hex_24.Def_Quantum_QuantumMechanics_Channel_AmplificationCore
import Theorems.hex_e9.hex_e9.Thm_QuantumChannel_dsProj_dsIncl_apply

set_option autoImplicit true
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    (k : ℕ) (V : ℋ₁ →ₗ[ℂ] ℋ₂) (i : Fin k) (x : DS k ℋ₁) :
    dsProj k ℋ₂ i (ampKrausFactor k V x) = V (dsProj k ℋ₁ i x) := by
  classical
  dsimp only [ampKrausFactor]
  simp [Finset.sum_apply, dsProj_dsIncl_apply]
end QuantumChannel
