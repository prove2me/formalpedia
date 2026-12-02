-- Prove2me | Theorems.hex_29.hex_39.Thm_TensorCFC_rpow_rTensor
-- name    : TensorCFC.rpow_rTensor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:46.079559+00:00
-- url     : https://prove2.me/theorems/2939537e-85dd-55ca-9afe-61a6b8418ff4
-- title:
--   Tensor CFC: rpow r Tensor
-- statement:
--   `CFC.rpow` commutes with `A ↦ A ⊗ 1` on positive linear endomorphisms.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L777-L783
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L777-L783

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
attribute [local instance] tensorCFCInst tensorNSCInst

theorem TensorCFC.rpow_rTensor (A : L ℋ₁) (p : ℝ) (hA : 0 ≤ A) :
    CFC.rpow (rTensorStarAlgHom (ℋ₂ := ℋ₂) A) p =
      rTensorStarAlgHom (CFC.rpow A p) := by sorry
