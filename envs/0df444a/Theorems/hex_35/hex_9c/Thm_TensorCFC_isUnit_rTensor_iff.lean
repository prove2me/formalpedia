-- Prove2me | Theorems.hex_35.hex_9c.Thm_TensorCFC_isUnit_rTensor_iff
-- name    : TensorCFC.isUnit_rTensor_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:25.799917+00:00
-- url     : https://prove2.me/theorems/359cfbe1-d8d2-55d9-8ce1-b29e6297b15a
-- title:
--   Tensor CFC: is Unit r Tensor iff
-- statement:
--   The Tensor CFC construction uses the is Unit r Tensor iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L267-L270
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L267-L270

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₁]

theorem TensorCFC.isUnit_rTensor_iff (B : L ℋ₁) :
    IsUnit (B.rTensor ℋ₂) ↔ IsUnit B := by sorry
