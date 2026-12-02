-- Prove2me | Theorems.hex_3b.hex_71.Thm_TensorCFC_isUnit_lTensor_iff
-- name    : TensorCFC.isUnit_lTensor_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:29.005318+00:00
-- url     : https://prove2.me/theorems/3b716a21-1123-5824-87be-732dac2ea6e3
-- title:
--   Tensor CFC: is Unit l Tensor iff
-- statement:
--   The Tensor CFC construction uses the is Unit l Tensor iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L296-L299
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L296-L299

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
omit [Nontrivial ℋ₂]

theorem TensorCFC.isUnit_lTensor_iff (B : L ℋ₂) :
    IsUnit (B.lTensor ℋ₁) ↔ IsUnit B := by sorry
