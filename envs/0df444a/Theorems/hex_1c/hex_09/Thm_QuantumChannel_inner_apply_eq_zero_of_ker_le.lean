-- Prove2me | Theorems.hex_1c.hex_09.Thm_QuantumChannel_inner_apply_eq_zero_of_ker_le
-- name    : QuantumChannel.inner_apply_eq_zero_of_ker_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:19.673757+00:00
-- url     : https://prove2.me/theorems/1c096342-f4ce-5964-b820-309083eaa38b
-- title:
--   Quantum Channel: inner apply eq zero of ker le
-- statement:
--   If the kernel of `A` is contained in the kernel of a symmetric operator `B`,
--   then a matrix coefficient of `B` vanishes whenever either eigenvalue of `A` does.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean#L248-L272
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorBridge.lean#L248-L272

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
set_option autoImplicit true
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u

theorem QuantumChannel.inner_apply_eq_zero_of_ker_le
    {ℋ : Type u} [Qudit ℋ]
    {A B : ℋ →L[ℂ] ℋ}
    (hB : B.IsSymmetric)
    {ι : Type*}
    (v : ι → ℋ) (μ : ι → ℝ)
    (hAv : ∀ k, A (v k) = (μ k : ℂ) • v k)
    (hker :
      LinearMap.ker (A : L ℋ) ≤ LinearMap.ker (B : L ℋ))
    {i j : ι}
    (hzero : μ i = 0 ∨ μ j = 0) :
    inner ℂ (v j) (B (v i)) = 0 := by sorry
