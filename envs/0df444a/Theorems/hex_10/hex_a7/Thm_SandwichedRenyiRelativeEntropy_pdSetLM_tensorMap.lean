-- Prove2me | Theorems.hex_10.hex_a7.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_tensorMap
-- name    : SandwichedRenyiRelativeEntropy.pdSetLM_tensorMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:12.489756+00:00
-- url     : https://prove2.me/theorems/10a79fe0-a71d-5d04-aa08-8c98a3089b67
-- title:
--   Sandwiched Renyi Relative Entropy: pd Set LM tensor Map
-- statement:
--   `TensorProduct.map` preserves `pdSetLM`: the tensor of two positive-definite
--       operators is positive-definite.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefiniteTensor.lean#L19-L55
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefiniteTensor.lean#L19-L55

import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.pdSetLM_tensorMap {ℋ₁ ℋ₂ : Type u₅} [Qudit ℋ₁] [Qudit ℋ₂]
    [Nontrivial ℋ₁] [Nontrivial ℋ₂]
    {A : L ℋ₁} {B : L ℋ₂} (hA : A ∈ pdSetLM (ℋ := ℋ₁)) (hB : B ∈ pdSetLM (ℋ
      := ℋ₂)) :
    (TensorProduct.map A B : L (ℋ₁ ⊗[ℂ] ℋ₂)) ∈ pdSetLM (ℋ := ℋ₁ ⊗[ℂ]
      ℋ₂) := by sorry
